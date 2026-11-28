import Canon.Core

/-!
# Canon.Tests — тесты на непустоту (исполнимая часть шлюза G1)

Вынесены из Core.lean: ядро собирается быстро, тесты пересобираются только при изменении.
Все правила и числа здесь ТЕСТОВЫЕ, не норма.
-/

namespace Canon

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


/-! ### Тесты v0.3 (правило и числа — ТЕСТОВЫЕ, не норма)

Граф `two`: модель 0 (усталость планера) и модель 1 (защита от коррозии)
— посылки изделия 2. -/

def twoAdj : ℕ → Finset ℕ
  | 0 => {2}
  | 1 => {2}
  | _ + 2 => ∅

theorem twoAdj_wf : ∀ u, twoAdj u ⊆ ({0, 1, 2} : Finset ℕ)
  | 0 => by decide
  | 1 => by decide
  | _ + 2 => Finset.empty_subset _

theorem twoAdj_src : ∀ u, u ∉ ({0, 1, 2} : Finset ℕ) → twoAdj u = ∅
  | 0, h => (h (by decide)).elim
  | 1, h => (h (by decide)).elim
  | _ + 2, _ => rfl

def two : Graph ℕ where
  nodes := {0, 1, 2}
  adj := twoAdj
  kernel := fun _ _ => Kernel.deductive
  wf := twoAdj_wf
  src_wf := twoAdj_src

/-- ТЕСТОВЫЙ коэффициент: ресурсные испытания делятся на 5. -/
def kBound (e : Evidence ℕ) (x : ℕ) : ℕ :=
  match e.kind with
  | EvKind.fatigue => x / 5
  | _ => x

/-- ТЕСТОВОЕ правило: максимум подтверждений, ограниченный минимумом опровержений. -/
def testF (m : ℕ) (evs : List (Evidence ℕ)) : ℕ :=
  let cov := evs.filter (fun e => decide (m ∈ e.covers))
  let conf := (cov.filter (fun e => e.finding.isNone)).foldr
    (fun e acc => max (kBound e e.value) acc) 0
  cov.foldr (fun e acc =>
    match e.finding with
    | some y => min (kBound e y) acc
    | none => acc) conf

def testRule : Rule ℕ :=
  { models := {0, 1}, f := testF, cap := 60000, source := "TEST-ONLY" }

def evStand : Evidence ℕ :=
  { kind := .fatigue, covers := {0}, value := 75000, finding := none }
def evStandHalf : Evidence ℕ :=
  { kind := .fatigue, covers := {0}, value := 30000, finding := none }
def evStandCrack : Evidence ℕ :=
  { kind := .fatigue, covers := {0}, value := 75000, finding := some 50000 }
def evLead12 : Evidence ℕ :=
  { kind := .leaders, covers := {0, 1}, value := 12000, finding := none }
def evLead14 : Evidence ℕ :=
  { kind := .leaders, covers := {0, 1}, value := 14000, finding := none }

theorem TEST_stackOK_two : stackOK two 2 := by decide

theorem TEST_rule_grounded : testRule.grounded := by decide

/-- Стенд 75 000 / 5 = 15 000 для усталости; изделие ограничено коррозией на 12 000. -/
theorem TEST_fatigue_model : limOf testRule [evStand, evLead12] 0 = 15000 := by decide

theorem TEST_corrosion_limits : envC two (limOf testRule [evStand, evLead12]) 2 = 12000 := by
  decide

theorem TEST_corrosion_is_limiting :
    limOf testRule [evStand, evLead12] 1 = envC two (limOf testRule [evStand, evLead12]) 2 := by
  decide

/-- Ступень лидеров: 12 000 → 14 000 расширяет изделие. -/
theorem TEST_leaders_step : envC two (limOf testRule [evStand, evLead14]) 2 = 14000 := by
  decide

/-- Стенда нет вовсе: ресурс по лидерам, разрыва нет. -/
theorem TEST_no_stand : envC two (limOf testRule [evLead12]) 2 = 12000 := by decide

theorem TEST_no_stand_covered : uncovered testRule [evLead12] = ∅ := by decide

/-- Стенд не завершён (30 000 / 5 = 6 000): не разрыв, лидеры держат 12 000. -/
theorem TEST_stand_incomplete : limOf testRule [evStandHalf, evLead12] 0 = 12000 := by decide

/-- Трещина на стенде (50 000 / 5 = 10 000) не перекрывается лидерами 14 000. -/
theorem TEST_crack_caps : limOf testRule [evStandCrack, evLead14] 0 = 10000 := by decide

/-- Только стенд: коррозия не покрыта — разрыв и нулевая область. -/
theorem TEST_uncovered_corrosion : 1 ∈ uncovered testRule [evStand] := by decide

theorem TEST_uncovered_zero : envC two (limOf testRule [evStand]) 2 = 0 := by decide

/-- Правило, игнорирующее замечания, нарушает `refute`. -/
def badF (m : ℕ) (evs : List (Evidence ℕ)) : ℕ :=
  (evs.filter (fun e => decide (m ∈ e.covers))).foldr
    (fun e acc => max (kBound e e.value) acc) 0

def badRule : Rule ℕ :=
  { models := {0, 1}, f := badF, cap := 60000, source := "TEST-ONLY" }

theorem TEST_bad_rule : ¬ RuleOK badRule := by
  intro h
  have hle := h.refute 0 [] evStandCrack (by decide)
  revert hle
  decide

end Canon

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
#print axioms Canon.twoAdj_wf
#print axioms Canon.twoAdj_src
#print axioms Canon.TEST_stackOK_two
#print axioms Canon.TEST_rule_grounded
#print axioms Canon.TEST_fatigue_model
#print axioms Canon.TEST_corrosion_limits
#print axioms Canon.TEST_corrosion_is_limiting
#print axioms Canon.TEST_leaders_step
#print axioms Canon.TEST_no_stand
#print axioms Canon.TEST_no_stand_covered
#print axioms Canon.TEST_stand_incomplete
#print axioms Canon.TEST_crack_caps
#print axioms Canon.TEST_uncovered_corrosion
#print axioms Canon.TEST_uncovered_zero
#print axioms Canon.TEST_bad_rule
