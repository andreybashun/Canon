import Mathlib

/-!
# Canon.Core — единое ядро канона (заменяет Graph.lean, Local.lean, Debt.lean)

Соглашения (фиксируются для всего ядра):
* Ребро `u → v` означает «u — посылка, v — следствие»: `v ∈ G.adj u`.
* `Reach G s r` — из s по рёбрам достижимо r, то есть s лежит в стопке r.
* Стопка `Basis G r` — все посылки r (транзитивно), включая сам r.
* Заражение `taint` — отказавшие узлы стопки. Принцип шайбы: Cert ⇔ taint = ∅ (B-6, B-8 S2).

Два уровня:
* семантический (Prop): `Reach`, `Basis`, `taint`, `Cert` и теоремы о них;
* вычислимый (Finset): `basisC`, `taintC` с проверкой замкнутости `stackOK`.
  Если стопка не замкнута, вердикт не выдаётся (fail-safe), поэтому оценка
  числа итераций не требуется: замкнутость проверяется, а не доказывается.
-/

namespace Canon

/-! ## Статусы, ядра рёбер, классы долга -/

/-- D2: статус узла — чем он подтверждён. -/
inductive Status where
  | sound      -- выведено при зарегистрированных допущениях
  | assumption -- принято без вывода и зарегистрировано
  | procedural -- подтверждено исполнением регламентированной процедуры
  | open       -- не подтверждено
  deriving DecidableEq, Repr

/-- D1: тип ядра ребра. -/
inductive Kernel where
  | deductive  -- вывод по правилам, машинно проверяемый
  | empirical  -- данные, испытания, выдержки
  | procedural -- суждение, ревью, подпись
  deriving DecidableEq, Repr

/-- D-023 R2: пять классов незавершённости — почему узел не закрыт.
OPEN: класс `assumption` расходится с B-8 (принятое допущение — запись регистра A,
а не долг). Требуется решение: «ещё не принятое допущение» либо новая версия базы. -/
inductive DebtClass where
  | assumption
  | empirical
  | procedural
  | futureWork
  | rule
  deriving DecidableEq, Repr

/-! ## Граф гарантий (семантический уровень) -/

/-- Конечный граф гарантий над идентификаторами `α`. -/
structure Graph (α : Type) where
  nodes : Finset α
  /-- `adj u` — следствия u (рёбра u → v). -/
  adj    : α → Finset α
  /-- Тип ядра ребра. -/
  kernel : α → α → Kernel
  /-- Следствия лежат в графе. -/
  wf     : ∀ u, adj u ⊆ nodes
  /-- Вне графа рёбер нет (нужно для полноты вычислимой стопки). -/
  src_wf : ∀ u, u ∉ nodes → adj u = ∅

/-- D4: узел с утверждением и статусом (для реестров и трассировки). -/
structure Node (α : Type) where
  id : α
  claim  : String
  status : Status

/-- `Reach G s r`: из s по рёбрам «посылка → следствие» достижимо r. -/
inductive Reach {α : Type} (G : Graph α) (s : α) : α → Prop where
  | refl : Reach G s s
  | step {v w : α} : Reach G s v → w ∈ G.adj v → Reach G s w

section Semantic

variable {α : Type}

theorem Reach.trans {G : Graph α} {a b c : α}
    (h1 : Reach G a b) (h2 : Reach G b c) : Reach G a c := by
  induction h2 with
  | refl => exact h1
  | step _ hw ih => exact Reach.step ih hw

/-- Стопка r: все посылки r, транзитивно, включая сам r. -/
def Basis (G : Graph α) (r : α) : Set α := {s | Reach G s r}

/-- Заражение r: отказавшие узлы его стопки. -/
def taint (G : Graph α) (failed : Finset α) (r : α) : Set α :=
  {s | s ∈ failed ∧ Reach G s r}

theorem mem_taint {G : Graph α} {failed : Finset α} {r s : α} :
    s ∈ taint G failed r ↔ s ∈ failed ∧ Reach G s r := Iff.rfl

/-- Сертификат r: в стопке r нет отказавших узлов. -/
def Cert (G : Graph α) (failed : Finset α) (r : α) : Prop :=
  ∀ s, Reach G s r → s ∉ failed

/-- T-COLLAPSE (Принцип шайбы): отказ любого узла стопки снимает сертификат. -/
theorem T_COLLAPSE (G : Graph α) (failed : Finset α) {s r : α}
    (hs : Reach G s r) (hf : s ∈ failed) : ¬ Cert G failed r :=
  fun hc => hc s hs hf

/-- T-CERT-IFF (B-8 S2): Cert ⇔ taint = ∅. -/
theorem T_CERT_IFF (G : Graph α) (failed : Finset α) (r : α) :
    Cert G failed r ↔ taint G failed r = ∅ := by
  constructor
  · intro hc
    ext s
    constructor
    · intro h
      obtain ⟨hf, hs⟩ := mem_taint.mp h
      exact absurd hf (hc s hs)
    · intro h
      simp at h
  · intro h s hs hf
    have hmem : s ∈ taint G failed r := mem_taint.mpr ⟨hf, hs⟩
    rw [h] at hmem
    simp at hmem

/-- T-INHERIT (B-8 S1): заражение посылки наследуется следствием. -/
theorem T_INHERIT (G : Graph α) (failed : Finset α) {s m r : α}
    (hs : s ∈ taint G failed m) (hm : Reach G m r) : s ∈ taint G failed r :=
  mem_taint.mpr ⟨(mem_taint.mp hs).1, Reach.trans (mem_taint.mp hs).2 hm⟩

/-- T-LOCAL: отказы вне стопки не влияют на сертификат. -/
theorem T_LOCAL (G : Graph α) (failed : Finset α) (r : α)
    (h : ∀ s ∈ failed, ¬ Reach G s r) : Cert G failed r :=
  fun s hs hf => h s hf hs

/-! ### Связность (перенесено из Local.lean) -/

/-- Неориентированная связность. -/
inductive UndConn (G : Graph α) : α → α → Prop where
  | refl (u : α) : UndConn G u u
  | sym {u v : α} : UndConn G u v → UndConn G v u
  | step {u v w : α} : UndConn G u v → (v = w ∨ v ∈ G.adj w ∨ w ∈ G.adj v) → UndConn G u w
  | trans {u v w : α} : UndConn G u v → UndConn G v w → UndConn G u w

/-- Гипотеза общего корня. -/
def rootedAt (G : Graph α) (r0 : α) : Prop :=
  ∀ u ∈ G.nodes, Reach G r0 u

theorem reach_undconn {G : Graph α} {a b : α} (h : Reach G a b) : UndConn G a b := by
  induction h with
  | refl => exact UndConn.refl a
  | step _ hw ih => exact UndConn.step ih (Or.inr (Or.inr hw))

/-- T-CONN: граф с общим корнем связен. -/
theorem T_CONN (G : Graph α) (r0 u v : α)
    (hroot : rootedAt G r0) (hu : u ∈ G.nodes) (hv : v ∈ G.nodes) :
    UndConn G u v :=
  UndConn.trans (UndConn.sym (reach_undconn (hroot u hu))) (reach_undconn (hroot v hv))

end Semantic

/-! ## Вычислимый уровень -/

section Computable

variable {α : Type} [DecidableEq α]

/-- Непосредственные посылки v. -/
def preds (G : Graph α) (v : α) : Finset α :=
  G.nodes.filter (fun u => v ∈ G.adj u)

/-- Шаг расширения множества его посылками. -/
def grow (G : Graph α) (S : Finset α) : Finset α :=
  S ∪ S.biUnion (preds G)

/-- n шагов расширения. -/
def growN (G : Graph α) : ℕ → Finset α → Finset α
  | 0, S => S
  | n + 1, S => growN G n (grow G S)

/-- Вычислимая стопка: |nodes| + 1 шагов от {r}. -/
def basisC (G : Graph α) (r : α) : Finset α :=
  growN G (G.nodes.card + 1) {r}

/-- Вычислимое заражение. -/
def taintC (G : Graph α) (failed : Finset α) (r : α) : Finset α :=
  failed ∩ basisC G r

/-- Множество замкнуто относительно посылок. -/
def closed (G : Graph α) (S : Finset α) : Prop :=
  ∀ t ∈ S, preds G t ⊆ S

instance (G : Graph α) (S : Finset α) : Decidable (closed G S) := by
  unfold closed; infer_instance

/-- Стопка r вычислена полностью (проверяемое условие вердикта). -/
abbrev stackOK (G : Graph α) (r : α) : Prop := closed G (basisC G r)

theorem grow_sound (G : Graph α) (r : α) (S : Finset α)
    (hS : ∀ s ∈ S, Reach G s r) : ∀ s ∈ grow G S, Reach G s r := by
  intro s hs
  unfold grow at hs
  rcases Finset.mem_union.mp hs with h | h
  · exact hS s h
  · obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp h
    have hedge : t ∈ G.adj s := (Finset.mem_filter.mp hst).2
    exact Reach.trans (Reach.step Reach.refl hedge) (hS t ht)

theorem growN_sound (G : Graph α) (r : α) :
    ∀ (n : ℕ) (S : Finset α), (∀ s ∈ S, Reach G s r) →
      ∀ s ∈ growN G n S, Reach G s r := by
  intro n
  induction n with
  | zero => intro S hS; exact hS
  | succ n ih => intro S hS; exact ih (grow G S) (grow_sound G r S hS)

theorem mem_growN (G : Graph α) {a : α} :
    ∀ (n : ℕ) (S : Finset α), a ∈ S → a ∈ growN G n S := by
  intro n
  induction n with
  | zero => intro S h; exact h
  | succ n ih =>
    intro S h
    apply ih (grow G S)
    unfold grow
    exact Finset.mem_union_left _ h

theorem basisC_sound (G : Graph α) (r : α) {s : α} (h : s ∈ basisC G r) :
    Reach G s r := by
  refine growN_sound G r _ {r} ?_ s h
  intro t ht
  rw [Finset.mem_singleton] at ht
  subst ht
  exact Reach.refl

theorem mem_basisC_self (G : Graph α) (r : α) : r ∈ basisC G r :=
  mem_growN G _ _ (Finset.mem_singleton_self r)

/-- Замкнутое множество, содержащее r, содержит всю стопку r. -/
theorem closed_complete (G : Graph α) (S : Finset α) (hc : closed G S)
    {s r : α} (hr : r ∈ S) (h : Reach G s r) : s ∈ S := by
  revert hr
  induction h with
  | refl => intro hr; exact hr
  | @step v w _ hw ih =>
    intro hwS
    have hv : v ∈ G.nodes := by
      by_contra hnv
      rw [G.src_wf v hnv] at hw
      simp at hw
    exact ih (hc w hwS (Finset.mem_filter.mpr ⟨hv, hw⟩))

theorem taintC_sound (G : Graph α) (failed : Finset α) (r : α) {s : α}
    (hs : s ∈ taintC G failed r) : s ∈ taint G failed r := by
  obtain ⟨hf, hb⟩ := Finset.mem_inter.mp hs
  exact mem_taint.mpr ⟨hf, basisC_sound G r hb⟩

theorem taintC_complete (G : Graph α) (failed : Finset α) (r : α)
    (hok : stackOK G r) {s : α} (hs : s ∈ taint G failed r) :
    s ∈ taintC G failed r := by
  obtain ⟨hf, hreach⟩ := mem_taint.mp hs
  exact Finset.mem_inter.mpr
    ⟨hf, closed_complete G (basisC G r) hok (mem_basisC_self G r) hreach⟩

/-- T-VERDICT: при замкнутой стопке вычислимый вердикт совпадает с семантическим. -/
theorem T_VERDICT (G : Graph α) (failed : Finset α) (r : α) (hok : stackOK G r) :
    Cert G failed r ↔ taintC G failed r = ∅ := by
  constructor
  · intro hc
    by_contra hne
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨hf, hr⟩ := mem_taint.mp (taintC_sound G failed r hs)
    exact hc s hr hf
  · intro he s hs hf
    have h := taintC_complete G failed r hok (mem_taint.mpr ⟨hf, hs⟩)
    rw [he] at h
    simp at h

/-! ### Реестр долга (замена Debt.lean): заражение транзитивно -/

/-- D3: долг с владельцем и планом закрытия. -/
structure Debt (α : Type) where
  id : String
  cls    : DebtClass
  owner  : String
  plan   : String
  /-- Узел, на котором висит долг. -/
  origin : Option α

/-- D5: долги реестра, висящие на стопке r (а не только на самом r). -/
def debtTaint (G : Graph α) (ledger : List (Debt α)) (r : α) : List (Debt α) :=
  ledger.filter (fun d =>
    match d.origin with
    | some o => decide (o ∈ basisC G r)
    | none => false)

/-- Полнота: долг любой посылки r попадает в заражение r. -/
theorem debtTaint_complete (G : Graph α) (ledger : List (Debt α)) (r : α)
    (hok : stackOK G r) {d : Debt α} {o : α}
    (hd : d ∈ ledger) (ho : d.origin = some o) (hr : Reach G o r) :
    d ∈ debtTaint G ledger r := by
  have hb : o ∈ basisC G r :=
    closed_complete G (basisC G r) hok (mem_basisC_self G r) hr
  unfold debtTaint
  rw [List.mem_filter]
  exact ⟨hd, by simp [ho, hb]⟩

end Computable

/-! ## Тесты на непустоту (исполнимая часть шлюза G1)

Цепочка 0 → 1 → 2. Старое определение давало taint(2) = {0} ∩ {2} = ∅.
Если любой тест ниже не собирается, ядро не реализует Принцип шайбы. -/

def chainAdj : ℕ → Finset ℕ
  | 0 => {1}
  | 1 => {2}
  | _ + 2 => ∅

theorem chainAdj_wf : ∀ u, chainAdj u ⊆ ({0, 1, 2} : Finset ℕ)
  | 0 => by decide
  | 1 => by decide
  | _ + 2 => Finset.empty_subset _

theorem chainAdj_src : ∀ u, u ∉ ({0, 1, 2} : Finset ℕ) → chainAdj u = ∅
  | 0, h => (h (by decide)).elim
  | 1, h => (h (by decide)).elim
  | _ + 2, _ => rfl

def chain : Graph ℕ where
  nodes  := {0, 1, 2}
  adj    := chainAdj
  kernel := fun _ _ => Kernel.deductive
  wf     := chainAdj_wf
  src_wf := chainAdj_src

/-- Шайба (узел 0) на дне цепочки снимает сертификат вершины (узел 2). -/
theorem TEST_collapse_chain : ¬ Cert chain {0} 2 :=
  T_COLLAPSE chain {0}
    (Reach.step (Reach.step Reach.refl (by decide : 1 ∈ chain.adj 0))
      (by decide : 2 ∈ chain.adj 1))
    (by decide)

/-- Стопка вершины вычислена полностью. -/
theorem TEST_stackOK_chain : stackOK chain 2 := by decide

/-- Вычислимое заражение доходит до вершины (регрессия старого дефекта). -/
theorem TEST_taintC_chain : taintC chain {0} 2 = {0} := by decide

/-- Локальность: отказ следствия не заражает посылку. -/
theorem TEST_local_chain : Cert chain {2} 1 :=
  (T_VERDICT chain {2} 1 (by decide)).mpr (by decide)

/-- Долг на узле 0 наследуется вершиной 2. -/
def testLedger : List (Debt ℕ) :=
  [{ id := "S_TEST", cls := .futureWork, owner := "canon", plan := "test", origin := some 0 }]

theorem TEST_debt_chain : (debtTaint chain testLedger 2).length = 1 := by decide

end Canon

#print axioms Canon.Reach.trans
#print axioms Canon.mem_taint
#print axioms Canon.T_COLLAPSE
#print axioms Canon.T_CERT_IFF
#print axioms Canon.T_INHERIT
#print axioms Canon.T_LOCAL
#print axioms Canon.reach_undconn
#print axioms Canon.T_CONN
#print axioms Canon.grow_sound
#print axioms Canon.growN_sound
#print axioms Canon.mem_growN
#print axioms Canon.basisC_sound
#print axioms Canon.mem_basisC_self
#print axioms Canon.closed_complete
#print axioms Canon.taintC_sound
#print axioms Canon.taintC_complete
#print axioms Canon.T_VERDICT
#print axioms Canon.debtTaint_complete
#print axioms Canon.chainAdj_wf
#print axioms Canon.chainAdj_src
#print axioms Canon.TEST_collapse_chain
#print axioms Canon.TEST_stackOK_chain
#print axioms Canon.TEST_taintC_chain
#print axioms Canon.TEST_local_chain
#print axioms Canon.TEST_debt_chain
