import Mathlib

/-!
# Canon.Core v0.3.2 — единое ядро канона

v0.3.2: единый вердикт (`Verdict`), вид узла, исправления по G1.

v0.3: модели с областью из свидетельств (стенд, лидеры) по правилу из нормы;
покрытие механизмов; подтверждение не уменьшает, опровержение не увеличивает L.

v0.2: утверждения с областью (наработка);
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

/-- D-023 R2 (ред. 0.3.2): классы незавершённости — почему узел не закрыт.
Класс `assumption` убран по G1: принятое допущение — запись регистра A, а не долг. -/
inductive DebtClass where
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


/-! ## v0.3.2. Свидетельства, правило ресурса, единый вердикт

Изменения по G1 (атаки 1–10):
* вид узла задаётся контекстом графа, а не правилом ресурса;
* единое множество разрывов `gapsAll` и один вердикт `Verdict`;
* `RuleOK` требует независимости от порядка свидетельств (`perm`) и верхней
  границы по замечанию из нормы (`capFinding`): трещину нельзя проигнорировать;
* ресурс изделия считается только по моделям стопки (`envOf`); нет моделей — 0;
* ресурсный сертификат связан с графом (`lifeOK`).

Свидетельство — данные на дату, а не слот: незавершённые испытания не разрыв,
стенда может не быть. Правило ресурса берётся из нормы (`source`); пусто — разрыв. -/

/-- Вид узла графа гарантий. -/
inductive NodeKind where
  | model     -- модель механизма (коррозия, усталость): нужна покрывающая её улика
  | evidence  -- свидетельство (стенд, лидеры, осмотр): нужен источник
  | norm      -- норма: нужна ссылка на документ
  | composite -- составной узел (агрегат, изделие): нужны посылки
  deriving DecidableEq, Repr

/-- Вид свидетельства. -/
inductive EvKind where
  | static   -- статические испытания
  | fatigue  -- ресурсные испытания (с коэффициентом из нормы)
  | leaders  -- эксплуатация бортов-лидеров
  deriving DecidableEq, Repr

/-- Запись свидетельства: узел графа, вид, покрытые модели, значение на дату, замечание. -/
structure Evidence (α : Type) where
  /-- Узел-свидетельство в графе. -/
  node : α
  kind : EvKind
  covers : Finset α
  /-- Наработка на дату без замечаний. -/
  value : ℕ
  /-- Наработка, на которой обнаружено замечание (трещина, разрушение), если есть. -/
  finding : Option ℕ

/-- Правило установления ресурса модели (данные из нормы, не канон). -/
structure Rule (α : Type) where
  /-- Ресурс модели по набору свидетельств. -/
  f : α → List (Evidence α) → ℕ
  /-- Верхняя граница ресурса по замечанию (из нормы). -/
  bound : Evidence α → ℕ → ℕ
  /-- Происхождение правила. Пусто — разрыв на всех моделях. -/
  source : String

/-- Обязательные свойства любого правила ресурса. -/
structure RuleOK {α : Type} (r : Rule α) : Prop where
  zero : ∀ m evs, (∀ e ∈ evs, m ∉ e.covers) → r.f m evs = 0
  cov : ∀ m evs (e : Evidence α), m ∉ e.covers → r.f m (e :: evs) = r.f m evs
  confirm : ∀ m evs (e : Evidence α), e.finding = none → r.f m evs ≤ r.f m (e :: evs)
  refute : ∀ m evs (e : Evidence α), e.finding ≠ none → r.f m (e :: evs) ≤ r.f m evs
  perm : ∀ m (l₁ l₂ : List (Evidence α)), l₁.Perm l₂ → r.f m l₁ = r.f m l₂
  capFinding : ∀ m evs (e : Evidence α) y, m ∈ e.covers → e.finding = some y →
    r.f m (e :: evs) ≤ r.bound e y

/-- T-REFUTE-ANYWHERE: замечание в любом месте набора ограничивает ресурс сверху. -/
theorem T_REFUTE_ANYWHERE {α : Type} (r : Rule α) (hr : RuleOK r) {m : α}
    {evs : List (Evidence α)} {e : Evidence α} {y : ℕ}
    (he : e ∈ evs) (hm : m ∈ e.covers) (hy : e.finding = some y) :
    r.f m evs ≤ r.bound e y := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  exact le_trans (le_of_eq (hr.perm m _ _ List.perm_middle))
    (hr.capFinding m (s ++ t) e y hm hy)

/-- Контекст графа: виды узлов, статусы, реестры, правило, свидетельства. -/
structure Ctx (α : Type) where
  kind : α → NodeKind
  st : α → Status
  ledger : List (Debt α)
  /-- Регистр допущений A: статус `assumption` допустим только для узлов из него. -/
  areg : Finset α
  /-- Ссылка: документ нормы или источник свидетельства. -/
  ref : α → String
  rule : Rule α
  evs : List (Evidence α)

section Verdict

variable {α : Type} [DecidableEq α]

/-- Модель m покрыта: есть запись свидетельства, чей узел — свидетельство с ребром в m. -/
abbrev covered (G : Graph α) (c : Ctx α) (m : α) : Prop :=
  ∃ e ∈ c.evs, m ∈ e.covers ∧ m ∈ G.adj e.node ∧ c.kind e.node = NodeKind.evidence

instance (G : Graph α) (c : Ctx α) (m : α) : Decidable (covered G c m) := by
  unfold covered; infer_instance

/-- Разрыв: узел не выведен по одной из восьми причин. -/
abbrev isGap (G : Graph α) (c : Ctx α) (s : α) : Prop :=
  c.st s = Status.open ∨
  (∃ d ∈ c.ledger, d.origin = some s) ∨
  (c.st s = Status.assumption ∧ s ∉ c.areg) ∨
  ((c.kind s = NodeKind.norm ∨ c.kind s = NodeKind.evidence) ∧ c.ref s = "") ∨
  (c.kind s = NodeKind.composite ∧ preds G s = ∅) ∨
  (c.kind s = NodeKind.model ∧ ¬ covered G c s) ∨
  (c.kind s = NodeKind.model ∧ c.rule.source = "") ∨
  (∃ w ∈ G.adj s, w ∈ basisC G s)

instance (G : Graph α) (c : Ctx α) (s : α) : Decidable (isGap G c s) := by
  unfold isGap; infer_instance

/-- Единое множество разрывов графа. -/
def gapsAll (G : Graph α) (c : Ctx α) : Finset α :=
  G.nodes.filter (fun s => isGap G c s)

/-- Реестр долга корректен: у каждого долга есть узел, владелец и процедура. -/
abbrev ledgerOK (c : Ctx α) : Prop :=
  ∀ d ∈ c.ledger, d.origin ≠ none ∧ d.owner ≠ "" ∧ d.plan ≠ ""

instance (c : Ctx α) : Decidable (ledgerOK c) := by
  unfold ledgerOK; infer_instance

/-- Единый вердикт: узел в графе, реестр корректен, в стопке нет разрывов. -/
abbrev Verdict (G : Graph α) (c : Ctx α) (r : α) : Prop :=
  r ∈ G.nodes ∧ ledgerOK c ∧ Cert G (gapsAll G c) r

theorem mem_gapsAll {G : Graph α} {c : Ctx α} {s : α}
    (hn : s ∈ G.nodes) (hg : isGap G c s) : s ∈ gapsAll G c :=
  Finset.mem_filter.mpr ⟨hn, hg⟩

/-- T-V-GAP: разрыв в стопке снимает вердикт. -/
theorem T_V_GAP (G : Graph α) (c : Ctx α) {s r : α}
    (hn : s ∈ G.nodes) (hg : isGap G c s) (hr : Reach G s r) : ¬ Verdict G c r := by
  rintro ⟨-, -, h3⟩
  exact T_COLLAPSE G _ hr (mem_gapsAll hn hg) h3

/-- T-V-ROOT: узел вне графа не сертифицируется. -/
theorem T_V_ROOT (G : Graph α) (c : Ctx α) {r : α} (hr : r ∉ G.nodes) :
    ¬ Verdict G c r := by
  rintro ⟨h1, -, -⟩
  exact hr h1

/-- T-V-LEDGER: долг без узла делает реестр некорректным. -/
theorem T_V_LEDGER (G : Graph α) (c : Ctx α) (r : α) {d : Debt α}
    (hd : d ∈ c.ledger) (ho : d.origin = none) : ¬ Verdict G c r := by
  rintro ⟨-, h2, -⟩
  exact (h2 d hd).1 ho

theorem T_V_OPEN (G : Graph α) (c : Ctx α) {s r : α}
    (hn : s ∈ G.nodes) (h : c.st s = Status.open) (hr : Reach G s r) : ¬ Verdict G c r :=
  T_V_GAP G c hn (Or.inl h) hr

theorem T_V_DEBT (G : Graph α) (c : Ctx α) {s r : α} {d : Debt α}
    (hn : s ∈ G.nodes) (hd : d ∈ c.ledger) (ho : d.origin = some s) (hr : Reach G s r) :
    ¬ Verdict G c r :=
  T_V_GAP G c hn (Or.inr (Or.inl ⟨d, hd, ho⟩)) hr

theorem T_V_ASSUME (G : Graph α) (c : Ctx α) {s r : α}
    (hn : s ∈ G.nodes) (h : c.st s = Status.assumption) (ha : s ∉ c.areg)
    (hr : Reach G s r) : ¬ Verdict G c r :=
  T_V_GAP G c hn (Or.inr (Or.inr (Or.inl ⟨h, ha⟩))) hr

theorem T_V_NOREF (G : Graph α) (c : Ctx α) {s r : α}
    (hn : s ∈ G.nodes) (hk : c.kind s = NodeKind.norm ∨ c.kind s = NodeKind.evidence)
    (h : c.ref s = "") (hr : Reach G s r) : ¬ Verdict G c r :=
  T_V_GAP G c hn (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩)))) hr

theorem T_V_LEAF (G : Graph α) (c : Ctx α) {s r : α}
    (hn : s ∈ G.nodes) (hk : c.kind s = NodeKind.composite) (h : preds G s = ∅)
    (hr : Reach G s r) : ¬ Verdict G c r :=
  T_V_GAP G c hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩))))) hr

theorem T_V_UNCOVERED (G : Graph α) (c : Ctx α) {s r : α}
    (hn : s ∈ G.nodes) (hk : c.kind s = NodeKind.model) (h : ¬ covered G c s)
    (hr : Reach G s r) : ¬ Verdict G c r :=
  T_V_GAP G c hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩)))))) hr

theorem T_V_UNGROUNDED (G : Graph α) (c : Ctx α) {s r : α}
    (hn : s ∈ G.nodes) (hk : c.kind s = NodeKind.model) (h : c.rule.source = "")
    (hr : Reach G s r) : ¬ Verdict G c r :=
  T_V_GAP G c hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, h⟩))))))) hr

theorem T_V_CYCLE (G : Graph α) (c : Ctx α) {s r w : α}
    (hn : s ∈ G.nodes) (hw : w ∈ G.adj s) (hws : Reach G w s)
    (hr : Reach G s r) (hok : stackOK G s) : ¬ Verdict G c r := by
  have hb : w ∈ basisC G s :=
    closed_complete G (basisC G s) hok (mem_basisC_self G s) hws
  exact T_V_GAP G c hn
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hw, hb⟩))))))) hr

/-- T-V-COMPUTE: вычислимая форма вердикта. -/
theorem T_V_COMPUTE (G : Graph α) (c : Ctx α) (r : α) (hok : stackOK G r) :
    Verdict G c r ↔ r ∈ G.nodes ∧ ledgerOK c ∧ taintC G (gapsAll G c) r = ∅ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (T_VERDICT G _ r hok).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (T_VERDICT G _ r hok).mpr h3⟩

/-! ### Ресурс изделия по моделям стопки -/

/-- Модели в стопке r. -/
def modelsIn (G : Graph α) (kind : α → NodeKind) (r : α) : Finset α :=
  (basisC G r).filter (fun s => kind s = NodeKind.model)

/-- Ресурс изделия: минимум ресурсов моделей стопки; нет моделей — 0 (нет обоснования). -/
def envOf (G : Graph α) (kind : α → NodeKind) (g : α → ℕ) (r : α) : ℕ :=
  if h : (modelsIn G kind r).Nonempty then (modelsIn G kind r).inf' h g else 0

/-- Ресурс изделия в контексте. -/
def envM (G : Graph α) (c : Ctx α) (r : α) : ℕ :=
  envOf G c.kind (fun m => c.rule.f m c.evs) r

theorem envOf_le {G : Graph α} {kind : α → NodeKind} {g : α → ℕ} {r m : α}
    (hm : m ∈ modelsIn G kind r) : envOf G kind g r ≤ g m := by
  unfold envOf
  split_ifs with h
  all_goals first
    | exact Finset.inf'_le g hm
    | exact absurd (⟨m, hm⟩ : (modelsIn G kind r).Nonempty) h

/-- T-ENV-MONO: ресурс изделия монотонен по ресурсам моделей стопки. -/
theorem T_ENV_MONO (G : Graph α) (kind : α → NodeKind) (g g' : α → ℕ) (r : α)
    (h : ∀ m ∈ modelsIn G kind r, g m ≤ g' m) : envOf G kind g r ≤ envOf G kind g' r := by
  unfold envOf
  split_ifs with hne
  · exact Finset.le_inf' hne g' (fun b hb => le_trans (Finset.inf'_le g hb) (h b hb))
  · exact le_rfl

/-- T-ENV-NOMODELS: стопка без моделей даёт ресурс 0. -/
theorem T_ENV_NOMODELS (G : Graph α) (kind : α → NodeKind) (g : α → ℕ) (r : α)
    (h : ¬ (modelsIn G kind r).Nonempty) : envOf G kind g r = 0 := by
  simp [envOf, h]

/-- T-CONFIRM: подтверждение не уменьшает ресурс изделия. -/
theorem T_CONFIRM (G : Graph α) (kind : α → NodeKind) (r : Rule α) (hr : RuleOK r)
    (evs : List (Evidence α)) (e : Evidence α) (he : e.finding = none) (x : α) :
    envOf G kind (fun m => r.f m evs) x ≤ envOf G kind (fun m => r.f m (e :: evs)) x :=
  T_ENV_MONO G kind _ _ x (fun m _ => hr.confirm m evs e he)

/-- T-REFUTE: замечание не увеличивает ресурс изделия. -/
theorem T_REFUTE (G : Graph α) (kind : α → NodeKind) (r : Rule α) (hr : RuleOK r)
    (evs : List (Evidence α)) (e : Evidence α) (he : e.finding ≠ none) (x : α) :
    envOf G kind (fun m => r.f m (e :: evs)) x ≤ envOf G kind (fun m => r.f m evs) x :=
  T_ENV_MONO G kind _ _ x (fun m _ => hr.refute m evs e he)

/-- T-COVERAGE-LOCAL: свидетельство, не покрывающее моделей стопки, ресурс не меняет. -/
theorem T_COVERAGE_LOCAL (G : Graph α) (kind : α → NodeKind) (r : Rule α) (hr : RuleOK r)
    (evs : List (Evidence α)) (e : Evidence α) (x : α)
    (hloc : ∀ m ∈ modelsIn G kind x, m ∉ e.covers) :
    envOf G kind (fun m => r.f m (e :: evs)) x = envOf G kind (fun m => r.f m evs) x :=
  le_antisymm
    (T_ENV_MONO G kind _ _ x (fun m hm => le_of_eq (hr.cov m evs e (hloc m hm))))
    (T_ENV_MONO G kind _ _ x (fun m hm => le_of_eq (hr.cov m evs e (hloc m hm)).symm))

/-! ### Ресурсный сертификат, связанный с графом -/

/-- Ресурсный сертификат корректен в контексте: L > 0 и не выше ресурса изделия. -/
abbrev lifeOK (G : Graph α) (c : Ctx α) (r : α) (L : LifeCert) : Prop :=
  L.wf ∧ 0 < L.proven ∧ L.proven ≤ envM G c r

instance (G : Graph α) (c : Ctx α) (r : α) (L : LifeCert) : Decidable (lifeOK G c r L) := by
  unfold lifeOK; infer_instance

/-- T-LIFE-V: вердикт, корректный ресурсный сертификат и ограничитель борта дают
наработку не выше ресурса каждой модели стопки (Принцип шайбы поточечно). -/
theorem T_LIFE_V (G : Graph α) (c : Ctx α) (r : α) (L : LifeCert) (u : ℕ)
    (hl : lifeOK G c r L) (hg : L.guard u) :
    ∀ m ∈ modelsIn G c.kind r, u ≤ c.rule.f m c.evs := by
  intro m hm
  obtain ⟨-, -, h3⟩ := hl
  exact le_trans hg (le_trans h3 (envOf_le hm))

/-- T-LIFE-NOMODELS: без моделей в стопке ресурсного сертификата нет. -/
theorem T_LIFE_NOMODELS (G : Graph α) (c : Ctx α) (r : α) (L : LifeCert)
    (h : ¬ (modelsIn G c.kind r).Nonempty) : ¬ lifeOK G c r L := by
  rintro ⟨_, hpos, hle⟩
  have h0 : envM G c r = 0 := T_ENV_NOMODELS G c.kind _ r h
  omega

end Verdict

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
#print axioms Canon.T_ENVELOPE
#print axioms Canon.T_LIMITING
#print axioms Canon.T_EXTEND
#print axioms Canon.T_LIFE_SAFE
#print axioms Canon.T_DISCHARGE
#print axioms Canon.T_DEBT_ZERO
#print axioms Canon.T_REFUTE_ANYWHERE
#print axioms Canon.mem_gapsAll
#print axioms Canon.T_V_GAP
#print axioms Canon.T_V_ROOT
#print axioms Canon.T_V_LEDGER
#print axioms Canon.T_V_OPEN
#print axioms Canon.T_V_DEBT
#print axioms Canon.T_V_ASSUME
#print axioms Canon.T_V_NOREF
#print axioms Canon.T_V_LEAF
#print axioms Canon.T_V_UNCOVERED
#print axioms Canon.T_V_UNGROUNDED
#print axioms Canon.T_V_CYCLE
#print axioms Canon.T_V_COMPUTE
#print axioms Canon.envOf_le
#print axioms Canon.T_ENV_MONO
#print axioms Canon.T_ENV_NOMODELS
#print axioms Canon.T_CONFIRM
#print axioms Canon.T_REFUTE
#print axioms Canon.T_COVERAGE_LOCAL
#print axioms Canon.T_LIFE_V
#print axioms Canon.T_LIFE_NOMODELS
