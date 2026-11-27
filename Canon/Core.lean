import Mathlib

/-!
# Canon.Core v0.2 — единое ядро канона

v0.2: разрывы из статусов и реестра; утверждения с областью (наработка);
ресурсный сертификат Cert(T) = Proven(L) ∧ Guard(u ≤ L) ∧ Sorry(L → T).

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

/-! ## v0.2. Разрывы: невыведенные узлы и узлы с долгом -/

section Gaps

variable {α : Type} [DecidableEq α]

/-- Разрывы графа: узлы со статусом `open` или с долгом в реестре. -/
def gaps (G : Graph α) (st : α → Status) (ledger : List (Debt α)) : Finset α :=
  G.nodes.filter (fun s => st s = Status.open ∨ ∃ d ∈ ledger, d.origin = some s)

/-- T-GAP: невыведенный узел стопки снимает сертификат. -/
theorem T_GAP (G : Graph α) (st : α → Status) (ledger : List (Debt α)) {s r : α}
    (hs : Reach G s r) (hn : s ∈ G.nodes) (ho : st s = Status.open) :
    ¬ Cert G (gaps G st ledger) r :=
  T_COLLAPSE G _ hs (Finset.mem_filter.mpr ⟨hn, Or.inl ho⟩)

/-- T-GAP-DEBT: узел с долгом в реестре снимает сертификат. -/
theorem T_GAP_DEBT (G : Graph α) (st : α → Status) (ledger : List (Debt α)) {s r : α}
    {d : Debt α} (hs : Reach G s r) (hn : s ∈ G.nodes) (hd : d ∈ ledger)
    (ho : d.origin = some s) : ¬ Cert G (gaps G st ledger) r :=
  T_COLLAPSE G _ hs (Finset.mem_filter.mpr ⟨hn, Or.inr ⟨d, hd, ho⟩⟩)

end Gaps

/-! ## v0.2. Утверждения с областью: одна координата — наработка

`lim s` — верхняя граница подтверждённой области узла s: утверждение s
подтверждено на [0, lim s]. Принцип шайбы поточечно: в точке e сертификат есть,
если в стопке нет разрывов и e лежит в области каждого узла стопки. -/

section Envelope

variable {α : Type} [DecidableEq α]

/-- Сертификат r в точке наработки e. -/
def CertAt (G : Graph α) (failed : Finset α) (lim : α → ℕ) (r : α) (e : ℕ) : Prop :=
  ∀ s, Reach G s r → s ∉ failed ∧ e ≤ lim s

/-- Область изделия: минимум областей по стопке (вычислимо). -/
def envC (G : Graph α) (lim : α → ℕ) (r : α) : ℕ :=
  (basisC G r).inf' ⟨r, mem_basisC_self G r⟩ lim

/-- T-ENVELOPE: в чистой стопке сертификат в точке e ⇔ e не выше области изделия. -/
theorem T_ENVELOPE (G : Graph α) (failed : Finset α) (lim : α → ℕ) (r : α) (e : ℕ)
    (hok : stackOK G r) (hclean : ∀ s, Reach G s r → s ∉ failed) :
    CertAt G failed lim r e ↔ e ≤ envC G lim r := by
  constructor
  · intro h
    exact Finset.le_inf' _ lim (fun b hb => (h b (basisC_sound G r hb)).2)
  · intro he s hs
    have hb : s ∈ basisC G r := closed_complete G (basisC G r) hok (mem_basisC_self G r) hs
    exact ⟨hclean s hs, le_trans he (Finset.inf'_le lim hb)⟩

/-- T-LIMITING: ограничивающий узел существует и лежит в стопке. -/
theorem T_LIMITING (G : Graph α) (lim : α → ℕ) (r : α) :
    ∃ s, Reach G s r ∧ envC G lim r = lim s := by
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_inf' ⟨r, mem_basisC_self G r⟩ lim
  exact ⟨s, basisC_sound G r hs, heq⟩

/-- T-EXTEND: расширение области любого узла не сужает область изделия. -/
theorem T_EXTEND (G : Graph α) (lim lim' : α → ℕ) (r : α) (h : ∀ s, lim s ≤ lim' s) :
    envC G lim r ≤ envC G lim' r :=
  Finset.le_inf' _ lim' (fun b hb => le_trans (Finset.inf'_le lim hb) (h b))

end Envelope

/-! ## v0.2. Ресурсный сертификат: Cert(T) = Proven(L) ∧ Guard(u ≤ L) ∧ Sorry(L → T)

Долг без цели T, владельца или процедуры гашения — разрыв (`wf`). -/

/-- Ресурсный сертификат: цель T, отработанный ресурс L, владелец и процедура долга. -/
structure LifeCert where
  target : ℕ
  proven : ℕ
  owner : String
  plan : String

/-- Корректность долга: L ≤ T, у долга есть владелец и процедура гашения. -/
def LifeCert.wf (c : LifeCert) : Prop :=
  c.proven ≤ c.target ∧ c.owner ≠ "" ∧ c.plan ≠ ""

instance (c : LifeCert) : Decidable c.wf := by
  unfold LifeCert.wf; infer_instance

/-- Остаток долга T − L. -/
def LifeCert.debt (c : LifeCert) : ℕ := c.target - c.proven

/-- Ограничитель: борт эксплуатируется в отработанной области. -/
def LifeCert.guard (c : LifeCert) (u : ℕ) : Prop := u ≤ c.proven
/-- Ограничитель разрешим. -/
instance (c : LifeCert) (u : ℕ) : Decidable (c.guard u) := by
  unfold LifeCert.guard; infer_instance

instance (c : LifeCert) (u : ℕ) : Decidable (c.guard u) := by
  unfold LifeCert.guard
  infer_instance

/-- Ступень гашения: отработанный ресурс поднимается до L'. -/
def LifeCert.step (c : LifeCert) (L' : ℕ) : LifeCert := { c with proven := L' }

section Life

variable {α : Type} [DecidableEq α]

/-- T-LIFE-SAFE: Proven(L) по стопке и Guard(u ≤ L) дают сертификат в точке u. -/
theorem T_LIFE_SAFE (G : Graph α) (failed : Finset α) (lim : α → ℕ) (r : α)
    (c : LifeCert) (u : ℕ) (hok : stackOK G r) (hclean : ∀ s, Reach G s r → s ∉ failed)
    (hproven : c.proven ≤ envC G lim r) (hguard : c.guard u) :
    CertAt G failed lim r u :=
  (T_ENVELOPE G failed lim r u hok hclean).mpr (le_trans hguard hproven)

end Life

/-- T-DISCHARGE: ступень гашения не увеличивает долг. -/
theorem T_DISCHARGE (c : LifeCert) (L' : ℕ) (h : c.proven ≤ L') :
    (c.step L').debt ≤ c.debt := by
  change c.target - L' ≤ c.target - c.proven
  omega

/-- T-DEBT-ZERO: при корректном долге он равен нулю ⇔ L = T. -/
theorem T_DEBT_ZERO (c : LifeCert) (hwf : c.wf) : c.debt = 0 ↔ c.proven = c.target := by
  obtain ⟨h1, -, -⟩ := hwf
  change c.target - c.proven = 0 ↔ c.proven = c.target
  omega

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


/-! ### Тесты v0.2 -/

/-- Статусы: узел 0 не выведен. -/
def stOpen0 : ℕ → Status := fun n => if n = 0 then Status.open else Status.sound

/-- Разрыв на дне цепочки снимает сертификат вершины. -/
theorem TEST_gap_chain : ¬ Cert chain (gaps chain stOpen0 []) 2 :=
  T_GAP chain stOpen0 []
    (Reach.step (Reach.step Reach.refl (by decide : 1 ∈ chain.adj 0))
      (by decide : 2 ∈ chain.adj 1))
    (by decide) (by decide)

/-- Долг на узле 0 снимает сертификат вершины. -/
theorem TEST_gap_debt_chain : ¬ Cert chain (gaps chain (fun _ => Status.sound) testLedger) 2 :=
  T_GAP_DEBT chain (fun _ => Status.sound) testLedger
    (Reach.step (Reach.step Reach.refl (by decide : 1 ∈ chain.adj 0))
      (by decide : 2 ∈ chain.adj 1))
    (d := { id := "S_TEST", cls := .futureWork, owner := "canon", plan := "test",
            origin := some 0 })
    (by decide) (by simp [testLedger]) rfl

/-- Области: модель 0 подтверждена до 20 000, модель 1 и изделие — до 60 000. -/
def lim1 : ℕ → ℕ := fun n => if n = 0 then 20000 else 60000

/-- После ступени лидеров модель 0 подтверждена до 25 000. -/
def lim2 : ℕ → ℕ := fun n => if n = 0 then 25000 else 60000

/-- Область изделия ограничена моделью 0. -/
theorem TEST_envelope_chain : envC chain lim1 2 = 20000 := by decide

/-- Ограничивающий узел — модель 0. -/
theorem TEST_limiting_chain : lim1 0 = envC chain lim1 2 := by decide

/-- Ступень лидеров расширяет область изделия до 25 000. -/
theorem TEST_extend_chain : envC chain lim2 2 = 25000 := by decide

/-- Борт с наработкой выше области изделия не сертифицирован. -/
theorem TEST_guard_chain : ¬ CertAt chain ∅ lim1 2 20001 := by
  intro h
  have hle := (T_ENVELOPE chain ∅ lim1 2 20001 (by decide) (by intro s _; simp)).mp h
  revert hle
  decide

/-- Ресурсный сертификат: T = 60 000, L = 20 000, долг 40 000; долг корректен. -/
def testLife : LifeCert :=
  { target := 60000, proven := 20000, owner := "lead-fleet", plan := "steps 5-10-15-20" }

theorem TEST_life_wf : testLife.wf := by decide

theorem TEST_life_debt : testLife.debt = 40000 := by decide

/-- Борт с наработкой 15 000 сертифицирован в своей точке. -/
theorem TEST_life_safe : CertAt chain ∅ lim1 2 15000 :=
  T_LIFE_SAFE chain ∅ lim1 2 testLife 15000 (by decide) (by intro s _; simp)
    (by decide) (by decide)

/-- Долг без владельца некорректен (разрыв). -/
theorem TEST_life_no_owner : ¬ ({ testLife with owner := "" } : LifeCert).wf := by decide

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
#print axioms Canon.T_GAP
#print axioms Canon.T_GAP_DEBT
#print axioms Canon.T_ENVELOPE
#print axioms Canon.T_LIMITING
#print axioms Canon.T_EXTEND
#print axioms Canon.T_LIFE_SAFE
#print axioms Canon.T_DISCHARGE
#print axioms Canon.T_DEBT_ZERO
#print axioms Canon.chainAdj_wf
#print axioms Canon.chainAdj_src
#print axioms Canon.TEST_collapse_chain
#print axioms Canon.TEST_stackOK_chain
#print axioms Canon.TEST_taintC_chain
#print axioms Canon.TEST_local_chain
#print axioms Canon.TEST_debt_chain
#print axioms Canon.TEST_gap_chain
#print axioms Canon.TEST_gap_debt_chain
#print axioms Canon.TEST_envelope_chain
#print axioms Canon.TEST_limiting_chain
#print axioms Canon.TEST_extend_chain
#print axioms Canon.TEST_guard_chain
#print axioms Canon.TEST_life_wf
#print axioms Canon.TEST_life_debt
#print axioms Canon.TEST_life_safe
#print axioms Canon.TEST_life_no_owner
