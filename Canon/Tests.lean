/-
Copyright (c) 2026 Andrey Bashun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrey Bashun
-/
import Canon.Core

/-!
# Canon.Tests — тесты на непустоту (исполнимая часть шлюза G1)

Вынесены из Core.lean: ядро собирается быстро, тесты пересобираются только при изменении.
Все правила и числа здесь ТЕСТОВЫЕ, не норма.
v0.3.2: тесты единого вердикта и негативные тесты на атаки G1.
v0.3.3: тесты решения по повреждению и экземпляра борта.
v0.3.4: два исхода, источник свидетельства, роли, привязка чисел к узлам, одобрение процедуры.
v0.3.5: глубина из issue report, класс микросреды, контрольные осмотры.
v0.3.6: программа ТО, память ячейки, нет самопродления.
v0.3.7: опровержение метода оценки по парку, конструктивный признак, атаки.
v0.3.8: области задач по октантному дереву, допуск SRM детали, критические сечения.
v0.3.9: цифровое SRM, разделимость доминирующих питтингов.
v0.3.10: ремонт закрывает только прежние находки; находка без глубины учитывается;
повторное поражение по виду ремонта.
v0.3.11: опровержение после полёта, участок блокировки, материал и вид коррозии.
v0.3.13: класс среды выдаёт модель класса среды (мастер-ЦД); в 0.3 она висит долгом.
v0.3.14: тесты не менялись (правка текста Г8 в ядре).
v0.3.17: тестовые правила ресурса (циклы и дни) со свойствами RuleOK — доказаны; петля из
узла по материалу и классу; последний report; ресурс ячейки по основаниям; доработка;
атаки проверки G1-2 (А1–А4) — отрицательные тесты.
v0.3.20: записи без источника не ослабляют допуск (Н10 G1-4); модели решения покрыты
свидетельством своей роли: замер после зачистки для метода, сверка для цифрового SRM (Н12);
наработка устанавливаемой детали (Н11); заменённая версия узла (Н13); узел локальных весов ЦД
борта в привязке (Н14).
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

/-! ### Тесты v0.3.2: единый вердикт (правило и числа — ТЕСТОВЫЕ, не норма)

Граф `six`: 0 — стенд (свидетельство), 1 — лидеры (свидетельство),
2 — усталость планера (модель), 3 — защита от коррозии (модель),
4 — изделие (составной), 5 — норма. Рёбра: 0→2, 1→2, 1→3, 2→4, 3→4, 5→4. -/

def sixAdj : ℕ → Finset ℕ
  | 0 => {2}
  | 1 => {2, 3}
  | 2 => {4}
  | 3 => {4}
  | 4 => ∅
  | 5 => {4}
  | _ + 6 => ∅

theorem sixAdj_wf : ∀ u, sixAdj u ⊆ ({0, 1, 2, 3, 4, 5} : Finset ℕ)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | _ + 6 => Finset.empty_subset _

theorem sixAdj_src : ∀ u, u ∉ ({0, 1, 2, 3, 4, 5} : Finset ℕ) → sixAdj u = ∅
  | 0, h => (h (by decide)).elim
  | 1, h => (h (by decide)).elim
  | 2, h => (h (by decide)).elim
  | 3, h => (h (by decide)).elim
  | 4, h => (h (by decide)).elim
  | 5, h => (h (by decide)).elim
  | _ + 6, _ => rfl

def six : Graph ℕ where
  nodes := {0, 1, 2, 3, 4, 5}
  adj := sixAdj
  kernel := fun _ _ => Kernel.deductive
  wf := sixAdj_wf
  src_wf := sixAdj_src

def sixKind : ℕ → NodeKind
  | 0 => NodeKind.evidence
  | 1 => NodeKind.evidence
  | 2 => NodeKind.model
  | 3 => NodeKind.model
  | 4 => NodeKind.composite
  | 5 => NodeKind.norm
  | _ + 6 => NodeKind.composite

/-- ТЕСТОВЫЙ коэффициент: ресурсные испытания делятся на 5. -/
def kBound (e : Evidence ℕ) (x : ℕ) : ℕ :=
  match e.kind with
  | EvKind.fatigue => x / 5
  | _ => x

/-! ### ТЕСТОВЫЕ правила ресурса (v0.3.17): максимум подтверждений наблюдающих записей,
покрывающих модель, ограниченный минимумом замечаний. Значение подтверждения `v` и граница
по замечанию `w` — параметры (`testRule`; ресурс типа, B-12, B-13). Свойства RuleOK
доказаны для любых `v`, `w` (`genRule_ok`). -/

/-- Запись учитывается правилом для модели m: покрывает m и наблюдает модель. -/
def useFor (m : ℕ) (e : Evidence ℕ) : Bool := decide (m ∈ e.covers) && e.kind.observes

/-- Шаг подтверждения: запись без замечания поднимает максимум. -/
def confStep (v : Evidence ℕ → ℕ) (e : Evidence ℕ) (acc : ℕ) : ℕ :=
  match e.finding with
  | some _ => acc
  | none => max (v e) acc

/-- Шаг замечания: запись с замечанием ограничивает минимумом. -/
def capStep (w : Evidence ℕ → ℕ → ℕ) (e : Evidence ℕ) (acc : ℕ) : ℕ :=
  match e.finding with
  | some y => min (w e y) acc
  | none => acc

/-- Ресурс по учтённым записям: максимум подтверждений, ограниченный замечаниями. -/
def capOf (v : Evidence ℕ → ℕ) (w : Evidence ℕ → ℕ → ℕ) (l : List (Evidence ℕ)) : ℕ :=
  l.foldr (capStep w) (l.foldr (confStep v) 0)

/-- ТЕСТОВОЕ правило по образцу. -/
def genRule (v : Evidence ℕ → ℕ) (w : Evidence ℕ → ℕ → ℕ) (src : String) : Rule ℕ :=
  { f := fun m evs => capOf v w (evs.filter (useFor m)), bound := w, source := src }

/-- ТЕСТОВОЕ правило ресурса (циклы). -/
def testRule : Rule ℕ := genRule (fun e => kBound e e.value) kBound "TEST-ONLY"

/-- ТЕСТОВОЕ календарное правило (дни): подтверждённый календарь без замечаний. -/

theorem confStep_none {v : Evidence ℕ → ℕ} {e : Evidence ℕ} (he : e.finding = none) (x : ℕ) :
    confStep v e x = max (v e) x := by
  first
    | simp [confStep, he]
    | (unfold confStep; rw [he])

theorem confStep_some {v : Evidence ℕ → ℕ} {e : Evidence ℕ} {y : ℕ} (he : e.finding = some y)
    (x : ℕ) : confStep v e x = x := by
  first
    | simp [confStep, he]
    | (unfold confStep; rw [he])

theorem capStep_none {w : Evidence ℕ → ℕ → ℕ} {e : Evidence ℕ} (he : e.finding = none)
    (x : ℕ) : capStep w e x = x := by
  first
    | simp [capStep, he]
    | (unfold capStep; rw [he])

theorem capStep_some {w : Evidence ℕ → ℕ → ℕ} {e : Evidence ℕ} {y : ℕ}
    (he : e.finding = some y) (x : ℕ) : capStep w e x = min (w e y) x := by
  first
    | simp [capStep, he]
    | (unfold capStep; rw [he])

theorem confStep_comm (v : Evidence ℕ → ℕ) (a b : Evidence ℕ) (x : ℕ) :
    confStep v a (confStep v b x) = confStep v b (confStep v a x) := by
  cases ha : a.finding with
  | some y => simp only [confStep_some ha]
  | none =>
    cases hb : b.finding with
    | some z => simp only [confStep_some hb]
    | none =>
      simp only [confStep_none ha, confStep_none hb]
      first
        | exact max_left_comm _ _ _
        | omega

theorem capStep_comm (w : Evidence ℕ → ℕ → ℕ) (a b : Evidence ℕ) (x : ℕ) :
    capStep w a (capStep w b x) = capStep w b (capStep w a x) := by
  cases ha : a.finding with
  | none => simp only [capStep_none ha]
  | some y =>
    cases hb : b.finding with
    | none => simp only [capStep_none hb]
    | some z =>
      simp only [capStep_some ha, capStep_some hb]
      first
        | exact min_left_comm _ _ _
        | omega

/-- Свёртка шагом, перестановочным попарно, не зависит от порядка записей. -/
theorem foldr_perm (g : Evidence ℕ → ℕ → ℕ) (hg : ∀ a b x, g a (g b x) = g b (g a x))
    (x : ℕ) {l₁ l₂ : List (Evidence ℕ)} (h : l₁.Perm l₂) : l₁.foldr g x = l₂.foldr g x := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (g a) ih
  | swap a b l =>
    first
      | exact hg _ _ _
      | (simp only [List.foldr_cons]; exact hg _ _ _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Свёртка замечаниями монотонна по начальному значению. -/
theorem capFold_mono (w : Evidence ℕ → ℕ → ℕ) (l : List (Evidence ℕ)) {a b : ℕ}
    (h : a ≤ b) : l.foldr (capStep w) a ≤ l.foldr (capStep w) b := by
  induction l with
  | nil => exact h
  | cons e l ih =>
    show capStep w e (l.foldr (capStep w) a) ≤ capStep w e (l.foldr (capStep w) b)
    cases hf : e.finding with
    | none =>
      simp only [capStep_none hf]
      exact ih
    | some y =>
      simp only [capStep_some hf]
      exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) ih)

theorem filter_skip {m : ℕ} {e : Evidence ℕ} {evs : List (Evidence ℕ)}
    (hu : useFor m e = false) : (e :: evs).filter (useFor m) = evs.filter (useFor m) := by
  first
    | simp [List.filter_cons, hu]
    | simp [List.filter, hu]

theorem filter_take {m : ℕ} {e : Evidence ℕ} {evs : List (Evidence ℕ)}
    (hu : useFor m e = true) : (e :: evs).filter (useFor m) = e :: evs.filter (useFor m) := by
  first
    | simp [List.filter_cons, hu]
    | simp [List.filter, hu]

theorem filter_none (m : ℕ) : ∀ evs : List (Evidence ℕ), (∀ e ∈ evs, m ∉ e.covers) →
    evs.filter (useFor m) = []
  | [], _ => rfl
  | e :: l, h => by
    have hm : m ∉ e.covers := h e (by simp)
    have hu : useFor m e = false := by simp [useFor, hm]
    rw [filter_skip hu]
    exact filter_none m l (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Свойства RuleOK для правила по образцу (Н5 проверки G1-2). -/
theorem genRule_ok (v : Evidence ℕ → ℕ) (w : Evidence ℕ → ℕ → ℕ) (src : String) :
    RuleOK (genRule v w src) :=
  { zero := by
      intro m evs h
      show capOf v w (evs.filter (useFor m)) = 0
      rw [filter_none m evs h] <;> rfl
    cov := by
      intro m evs e hm
      have hu : useFor m e = false := by simp [useFor, hm]
      show capOf v w ((e :: evs).filter (useFor m)) = capOf v w (evs.filter (useFor m))
      rw [filter_skip hu]
    confirm := by
      intro m evs e he
      show capOf v w (evs.filter (useFor m)) ≤ capOf v w ((e :: evs).filter (useFor m))
      cases hu : useFor m e with
      | false => exact le_of_eq (by rw [filter_skip hu])
      | true =>
        rw [filter_take hu]
        show _ ≤ capStep w e ((evs.filter (useFor m)).foldr (capStep w)
          (confStep v e ((evs.filter (useFor m)).foldr (confStep v) 0)))
        rw [capStep_none he, confStep_none he]
        exact capFold_mono w _ (le_max_right _ _)
    refute := by
      intro m evs e he
      show capOf v w ((e :: evs).filter (useFor m)) ≤ capOf v w (evs.filter (useFor m))
      cases hf : e.finding with
      | none => exact absurd hf he
      | some y =>
        cases hu : useFor m e with
        | false => exact le_of_eq (by rw [filter_skip hu])
        | true =>
          rw [filter_take hu]
          show capStep w e ((evs.filter (useFor m)).foldr (capStep w)
            (confStep v e ((evs.filter (useFor m)).foldr (confStep v) 0))) ≤ _
          rw [capStep_some hf, confStep_some hf]
          exact min_le_right _ _
    perm := by
      intro m l₁ l₂ h
      show capOf v w (l₁.filter (useFor m)) = capOf v w (l₂.filter (useFor m))
      have hp : (l₁.filter (useFor m)).Perm (l₂.filter (useFor m)) := by
        first
          | exact h.filter (useFor m)
          | exact List.Perm.filter (useFor m) h
      unfold capOf
      rw [foldr_perm (confStep v) (confStep_comm v) 0 hp]
      exact foldr_perm (capStep w) (capStep_comm w) _ hp
    capFinding := by
      intro m evs e y hm ho hy
      have hu : useFor m e = true := by simp [useFor, hm, ho]
      show capOf v w ((e :: evs).filter (useFor m)) ≤ w e y
      rw [filter_take hu]
      show capStep w e ((evs.filter (useFor m)).foldr (capStep w)
        (confStep v e ((evs.filter (useFor m)).foldr (confStep v) 0))) ≤ _
      rw [capStep_some hy]
      exact min_le_left _ _
    records := by
      intro m evs e ho
      have hu : useFor m e = false := by simp [useFor, ho]
      show capOf v w ((e :: evs).filter (useFor m)) = capOf v w (evs.filter (useFor m))
      rw [filter_skip hu] }

/-- Н5: тестовое правило ресурса обладает свойствами RuleOK. -/
theorem testRule_ok : RuleOK testRule := genRule_ok _ _ _

def evStand : Evidence ℕ :=
  { node := 0, kind := .fatigue, covers := {2}, value := 75000, finding := none,
    source := "TEST-SRC" }
def evStandHalf : Evidence ℕ :=
  { node := 0, kind := .fatigue, covers := {2}, value := 30000, finding := none,
    source := "TEST-SRC" }
def evStandCrack : Evidence ℕ :=
  { node := 0, kind := .fatigue, covers := {2}, value := 75000, finding := some 50000,
    source := "TEST-SRC" }
def evLead12 : Evidence ℕ :=
  { node := 1, kind := .leaders, covers := {2, 3}, value := 12000, finding := none,
    source := "TEST-SRC" }
def evLead14 : Evidence ℕ :=
  { node := 1, kind := .leaders, covers := {2, 3}, value := 14000, finding := none,
    source := "TEST-SRC" }
/-- Подделка: запись от узла-изделия, заявляющая покрытие коррозии. -/
def evFake : Evidence ℕ :=
  { node := 4, kind := .leaders, covers := {3}, value := 1000000, finding := none,
    source := "TEST-SRC" }

def ctxGood : Ctx ℕ :=
  { kind := sixKind, st := fun _ => Status.sound, ledger := [], areg := ∅,
    ref := fun _ => "TEST-REF", role := fun _ => Role.none, rule := testRule,
    evs := [evStand, evLead12], modelClasses := fun n => if n = 3 then {1} else ∅ }

theorem reach04 : Reach six 0 4 :=
  Reach.step (Reach.step Reach.refl (by decide : 2 ∈ six.adj 0)) (by decide : 4 ∈ six.adj 2)
theorem reach14 : Reach six 1 4 :=
  Reach.step (Reach.step Reach.refl (by decide : 2 ∈ six.adj 1)) (by decide : 4 ∈ six.adj 2)
theorem reach24 : Reach six 2 4 := Reach.step Reach.refl (by decide : 4 ∈ six.adj 2)
theorem reach34 : Reach six 3 4 := Reach.step Reach.refl (by decide : 4 ∈ six.adj 3)
theorem reach54 : Reach six 5 4 := Reach.step Reach.refl (by decide : 4 ∈ six.adj 5)

theorem TEST_stackOK_six : stackOK six 4 := by decide

/-- Непустота: при полной стопке вердикт истинен. -/
theorem TEST_verdict_good : Verdict six ctxGood 4 :=
  (T_V_COMPUTE six ctxGood 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩

/-- Ресурс изделия: усталость 15 000, коррозия 12 000 → 12 000. -/
theorem TEST_env_good : envM six ctxGood 4 = 12000 := by decide

def lifeGood : LifeCert :=
  { target := 60000, proven := 12000, owner := "lead-fleet", plan := "steps 5-10-15-20" }

theorem TEST_life_ok : lifeOK six ctxGood 4 lifeGood := by decide

/-- Атака 10: отработанный ресурс выше ресурса изделия. -/
theorem TEST_life_too_high : ¬ lifeOK six ctxGood 4 { lifeGood with proven := 15000 } := by
  decide

theorem TEST_life_zero : ¬ lifeOK six ctxGood 4 { lifeGood with proven := 0 } := by decide

/-- Стенда нет вовсе: вердикт по лидерам истинен. -/
theorem TEST_no_stand_verdict : Verdict six { ctxGood with evs := [evLead12] } 4 :=
  (T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩

theorem TEST_stand_incomplete : testRule.f 2 [evStandHalf, evLead12] = 12000 := by decide

theorem TEST_crack_caps : testRule.f 2 [evStandCrack, evLead14] = 10000 := by decide

/-- Атака 3: только стенд — коррозия не покрыта, вердикта нет. -/
theorem TEST_atk_uncovered : ¬ Verdict six { ctxGood with evs := [evStand] } 4 :=
  T_V_UNCOVERED six _ (by decide : (3 : ℕ) ∈ six.nodes) (by decide) (by decide) reach34

/-- Атака 9: запись от не-свидетельства не покрывает модель. -/
theorem TEST_atk_fake_evidence : ¬ Verdict six { ctxGood with evs := [evStand, evFake] } 4 :=
  T_V_UNCOVERED six _ (by decide : (3 : ℕ) ∈ six.nodes) (by decide) (by decide) reach34

/-- Атака 5: правило без источника — разрыв на моделях. -/
theorem TEST_atk_ungrounded :
    ¬ Verdict six { ctxGood with rule := { testRule with source := "" } } 4 :=
  T_V_UNGROUNDED six _ (by decide : (2 : ℕ) ∈ six.nodes) (by decide) rfl reach24

/-- Атака 4: изделие вне графа. -/
theorem TEST_atk_root : ¬ Verdict six ctxGood 99 :=
  T_V_ROOT six ctxGood (by decide)

/-- Атака 6: составной лист (без посылок). -/
theorem TEST_atk_leaf :
    ¬ Verdict six
      { ctxGood with kind := fun n => if n = 5 then NodeKind.composite else sixKind n } 4 :=
  T_V_LEAF six _ (by decide : (5 : ℕ) ∈ six.nodes) (by decide) (by decide) reach54

/-- Атака 7: допущение без записи в регистре. -/
theorem TEST_atk_assume :
    ¬ Verdict six
      { ctxGood with st := fun n => if n = 5 then Status.assumption else Status.sound } 4 :=
  T_V_ASSUME six _ (by decide : (5 : ℕ) ∈ six.nodes) (by decide) (by decide) reach54

/-- Допущение с записью в регистре — вердикт есть. -/
theorem TEST_assume_registered :
    Verdict six
      { ctxGood with st := fun n => if n = 5 then Status.assumption else Status.sound,
                     areg := {5} } 4 :=
  (T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩

/-- Норма без ссылки — разрыв. -/
theorem TEST_atk_noref :
    ¬ Verdict six { ctxGood with ref := fun n => if n = 5 then "" else "TEST-REF" } 4 :=
  T_V_NOREF six _ (by decide : (5 : ℕ) ∈ six.nodes) (by decide) (by decide) reach54

/-- Невыведенный узел (open) на дне стопки. -/
theorem TEST_atk_open :
    ¬ Verdict six { ctxGood with st := fun n => if n = 0 then Status.open else Status.sound } 4 :=
  T_V_OPEN six _ (by decide : (0 : ℕ) ∈ six.nodes) (by decide) reach04

def testDebt : Debt ℕ :=
  { id := "S_TEST", cls := .futureWork, owner := "canon", plan := "test", origin := some 1 }

def ctxDebt : Ctx ℕ := { ctxGood with ledger := [testDebt] }

def badDebt : Debt ℕ := { testDebt with origin := none }

def ctxBadLedger : Ctx ℕ := { ctxGood with ledger := [badDebt] }

/-- Долг на свидетельстве лидеров. -/
theorem TEST_atk_debt : ¬ Verdict six ctxDebt 4 :=
  T_V_DEBT six ctxDebt (d := testDebt) (by decide : (1 : ℕ) ∈ six.nodes)
    (List.mem_singleton_self testDebt) rfl reach14

/-- Долг без узла делает реестр некорректным. -/
theorem TEST_atk_ledger : ¬ Verdict six ctxBadLedger 4 :=
  T_V_LEDGER six ctxBadLedger 4 (d := badDebt) (List.mem_singleton_self badDebt) rfl

/-- Атака 6: цикл обоснований 0 ⇄ 1. -/
def cycAdj : ℕ → Finset ℕ
  | 0 => {1}
  | 1 => {0}
  | _ + 2 => ∅

theorem cycAdj_wf : ∀ u, cycAdj u ⊆ ({0, 1} : Finset ℕ)
  | 0 => by decide
  | 1 => by decide
  | _ + 2 => Finset.empty_subset _

theorem cycAdj_src : ∀ u, u ∉ ({0, 1} : Finset ℕ) → cycAdj u = ∅
  | 0, h => (h (by decide)).elim
  | 1, h => (h (by decide)).elim
  | _ + 2, _ => rfl

def cyc : Graph ℕ where
  nodes := {0, 1}
  adj := cycAdj
  kernel := fun _ _ => Kernel.deductive
  wf := cycAdj_wf
  src_wf := cycAdj_src

def ctxCyc : Ctx ℕ :=
  { kind := fun _ => NodeKind.composite, st := fun _ => Status.sound, ledger := [],
    areg := ∅, ref := fun _ => "TEST-REF", role := fun _ => Role.none, rule := testRule,
    evs := [] }

theorem TEST_atk_cycle : ¬ Verdict cyc ctxCyc 1 :=
  T_V_CYCLE cyc ctxCyc (w := 0) (by decide : (1 : ℕ) ∈ cyc.nodes)
    (by decide : (0 : ℕ) ∈ cyc.adj 1)
    (Reach.step Reach.refl (by decide : (1 : ℕ) ∈ cyc.adj 0))
    Reach.refl (by decide)

/-- Атака 1: правило, выбрасывающее свидетельства с трещиной, нарушает `capFinding`. -/
def dropF (m : ℕ) (evs : List (Evidence ℕ)) : ℕ :=
  (evs.filter (fun e => decide (m ∈ e.covers) && e.finding.isNone)).foldr
    (fun e acc => max (kBound e e.value) acc) 0

def dropRule : Rule ℕ := { f := dropF, bound := kBound, source := "TEST-ONLY" }

theorem TEST_atk_drop_crack : ¬ RuleOK dropRule := by
  intro h
  have hc := h.capFinding 2 [evLead14] evStandCrack 50000 (by decide) rfl rfl
  revert hc
  decide

/-- Атака 8: правило, зависящее от порядка свидетельств, нарушает `perm`. -/
def orderF (m : ℕ) (evs : List (Evidence ℕ)) : ℕ :=
  match (evs.filter (fun e => decide (m ∈ e.covers))).getLast? with
  | some e => if e.finding.isSome then 2 else 1
  | none => 0

def orderRule : Rule ℕ := { f := orderF, bound := kBound, source := "TEST-ONLY" }

theorem TEST_atk_order : ¬ RuleOK orderRule := by
  intro h
  have hp := h.perm 2 [evLead12, evStandCrack] [evStandCrack, evLead12]
    (List.Perm.swap evStandCrack evLead12 [])
  revert hp
  decide

/-! ### Тесты v0.3.3: решение по повреждению (числа ТЕСТОВЫЕ, не норма)

Глубина в мм, шаг петли — блок циклов. -/

/-- Затухающая петля: q = 1/2, g = 1/10 мм за шаг, свидетель B = 1/5 мм. -/
def loopDecay : LoopCert := { q := 1 / 2, g := 1 / 10, B := 1 / 5 }

/-- Растущая петля: q = 11/10 — свидетеля затухания нет. -/
def loopGrow : LoopCert := { q := 11 / 10, g := 1 / 10, B := 1 }

theorem TEST_loop_ok : loopDecay.ok := by
  norm_num [LoopCert.ok, loopDecay]

theorem TEST_loop_grow_bad : ¬ loopGrow.ok := by
  norm_num [LoopCert.ok, loopGrow]

/-- ТЕСТОВЫЙ выход модели петли (узел 3): для материала D16T и класса микросреды 1 —
затухающая петля; иначе вне области модели. -/
def loopT (m : ℕ) (p : String) (k : ℕ) : Option LoopCert :=
  if m = 3 ∧ p = "D16T" ∧ k = 1 then some loopDecay else none

theorem loopT_ok : loopT 3 "D16T" 1 = some loopDecay := by
  first
    | rfl
    | simp [loopT]
    | decide

/-- Питтинг 0,30 ± 0,05 мм; остаточная долговечность детали при потолке 0,55 мм — 5000 циклов;
граница 2000 циклов / 365 дней. -/
def caseAdmit : DamageCase :=
  { tail := "TEST-TAIL", report := "IR-TEST-001",
    depth := { value := 3 / 10, tol := 1 / 20 }, loop := loopDecay, resid := 5000,
    maxCycles := 2000, maxDays := 365, usage := 9000, date := 330, envClass := 1 }

/-- Допуск: свидетель затухания, 0 < 2000 ≤ 5000 циклов, 365 дней. -/
theorem TEST_case_admit : caseAdmit.outcome = Outcome.allow :=
  (T_OUTCOME_ADMIT caseAdmit).mpr
    (by norm_num [DamageCase.admitOK, LoopCert.ok, Meas.worst, caseAdmit, loopDecay])

theorem TEST_permit_admit : caseAdmit.permit = some ⟨2000, 365⟩ := by
  rw [permit_of_allow caseAdmit TEST_case_admit]
  rfl

/-- Траектория, сходящаяся к 0,2 мм от 0,3 мм: подчинена петле и в допуске измерения. -/
def trajA (n : ℕ) : ℚ := 1 / 5 + 1 / 10 * (1 / 2) ^ n

theorem trajA_step : ∀ n, trajA (n + 1) ≤ caseAdmit.loop.q * trajA n + caseAdmit.loop.g :=
  fun n => le_of_eq (by simp only [trajA, caseAdmit, loopDecay]; ring)

/-- Непустота T-ADMIT-SAFE: гипотезы выполнимы, повреждение не выходит за потолок 0,55 мм. -/
theorem TEST_admit_safe_traj : ∀ n, trajA n ≤ caseAdmit.depth.worst + caseAdmit.loop.B :=
  (T_ADMIT_SAFE caseAdmit TEST_case_admit trajA
    (by norm_num [trajA])
    (by norm_num [trajA, caseAdmit])
    trajA_step).1

/-- Растущая петля — свидетеля затухания нет — ремонт. -/
def caseGrow : DamageCase := { caseAdmit with loop := loopGrow }

theorem TEST_case_grow_repair : caseGrow.outcome = Outcome.repair :=
  T_NO_WITNESS caseGrow (by norm_num [LoopCert.ok, caseGrow, loopGrow])

/-- Глубокий питтинг 0,90 ± 0,05 мм: потолок 1,15 мм вне модели ресурса детали, остаточная
долговечность 0 — ремонт. -/
def caseDeep : DamageCase :=
  { caseAdmit with depth := { value := 9 / 10, tol := 1 / 20 }, resid := 0 }

theorem TEST_case_deep_repair : caseDeep.outcome = Outcome.repair :=
  T_DEFAULT_REPAIR caseDeep
    (by norm_num [DamageCase.admitOK, LoopCert.ok, Meas.worst, caseDeep, caseAdmit, loopDecay])

/-- Привязка чисел: метод оценки и петля — модель 3, прочность — модель 2,
процедура двойника — норма 5. -/
def bindSix : Binding ℕ :=
  { sizing := 3, strength := 2, loop := 3, procedure := 5, ledger := 5,
    geometry := 5, environment := 3, interval := 5, tailWeights := 3 }

/-- Issue report по ячейке 4: глубина 0,30 ± 0,05 мм, класс микросреды 1. -/
def evIssueCase : Evidence ℕ :=
  { node := 1, kind := .inspection, covers := {3}, value := 9000, finding := none,
    tail := "TEST-TAIL", date := 330, usage := 9000, source := "IR-TEST-001",
    cell := some 4, depth := some caseAdmit.depth, envClass := some 1, method := some 3,
    ctype := some 0, classBy := some 3, wFleet := "MDT-W1" }

/-- ТЕСТОВАЯ модель ресурса (цифровое SRM): остаточная долговечность детали при наработке
детали `u`: PANEL-1 — 14000 − u циклов при потере до 1 мм, PANEL-2 — 17000 − u циклов при
потере до 2 мм; глубже — 0. При наработке 9000 — 5000 и 8000 циклов. -/
def residT (p : String) (x : ℚ) (u : ℕ) : Option ℕ :=
  if p = "PANEL-1" then (if x ≤ 1 then some (14000 - u) else some 0)
  else if p = "PANEL-2" then (if x ≤ 2 then some (17000 - u) else some 0) else none

theorem residT_p1 {x : ℚ} (hx : x ≤ 1) (u : ℕ) : residT "PANEL-1" x u = some (14000 - u) := by
  unfold residT
  rw [if_pos rfl, if_pos hx]

theorem residT_p2 {x : ℚ} (hx : x ≤ 2) (u : ℕ) : residT "PANEL-2" x u = some (17000 - u) := by
  unfold residT
  rw [if_neg (show ¬ ("PANEL-2" = "PANEL-1") by decide), if_pos rfl, if_pos hx]

theorem residT_panel1 {x : ℚ} (hx : x ≤ 1) : residT "PANEL-1" x 9000 = some 5000 :=
  residT_p1 hx 9000

theorem residT_panel2 {x : ℚ} (hx : x ≤ 2) : residT "PANEL-2" x 9000 = some 8000 :=
  residT_p2 hx 9000

/-- ТЕСТОВАЯ модель класса среды (v0.3.19, узел 3): при глобальных весах MDT-W1 ячейка 4 —
класс 1; при локальных весах борта CDT-SPILL (местное событие: пролитая жидкость) — класс 2.
Другие веса и ячейки — вне области модели. -/
def envT (m : ℕ) (wf wt : String) (n : ℕ) : Option ℕ :=
  if m = 3 ∧ wf = "MDT-W1" ∧ n = 4 then (if wt = "CDT-SPILL" then some 2 else some 1)
  else none

/-- v0.3.20 (Н12): замер после зачистки по парку, сверенный с оценкой метода (узел 3). -/
def evSizeVal : Evidence ℕ :=
  { node := 1, kind := .cleaned, covers := {3}, value := 0, finding := none,
    source := "CL-TEST-VAL" }

/-- v0.3.20 (Н12): сверка цифрового SRM (узел 2) с прочностным расчётом и бумажным SRM. -/
def evRecon : Evidence ℕ :=
  { node := 0, kind := .reconciled, covers := {2}, value := 0, finding := none,
    source := "REC-TEST-001" }

/-- Контекст борта без записи исходного состояния ячейки. -/
def ctxBase : Ctx ℕ :=
  { ctxGood with evs := [evSizeVal, evRecon, evStand, evLead12, evIssueCase],
                 partOf := fun n => if n = 4 then some "PANEL-1" else none,
                 residual := fun _ => residT,
                 critical := fun n => if n = 4 then some false else none,
                 featuresOf := fun n => if n = 4 then some {0} else none,
                 modelFeatures := fun n => if n = 2 ∨ n = 3 then {0} else ∅,
                 materialOf := fun n => if n = 4 then some "D16T" else
                   if n = 2 then some "1163" else none,
                 modelTypes := fun n => if n = 3 then {0} else ∅,
                 elemClass := fun n => if n = 4 then some 1 else none,
                 ruleClasses := fun _ => {1},
                 intervalRule := fun _ _ n => n / 2,
                 modelDays := fun n => if n = 3 then 365 else 0,
                 loopOf := loopT,
                 envModel := envT,
                 modelMaterials := fun n => if n = 3 then {"D16T"} else ∅ }

/-- Исходное состояние ячейки 4 борта: с этой записи история ячейки известна. -/
def evBaseline : Evidence ℕ :=
  { node := 1, kind := .baseline, covers := ∅, value := 0, finding := none,
    tail := "TEST-TAIL", date := 10, source := "BL-TEST-001", cell := some 4 }

def ctxFull : Ctx ℕ := tailCtx ctxBase [evBaseline] []

/-- Помощник тестов: ячейка 4 — деталь PANEL-1, наработка детали 9000, потеря материала не
больше 1 мм — остаточная долговечность 5000 циклов. -/
theorem resid_panel (c : Ctx ℕ) (d : DamageCase) {b : Binding ℕ}
    (h1 : c.partOf 4 = some "PANEL-1")
    (hr : c.residual b.strength = residT) (hu : partUsage c 4 d = 9000)
    (hx : d.depth.worst + d.loop.B + d.removed ≤ 1)
    (hd : d.resid = 5000) : residOK c 4 b d :=
  residOK_of c 4 b d h1 hu (by rw [hr, hd]; exact residT_panel1 hx)

/-- Помощник тестов: ТЕСТОВОЕ правило интервала — половина остаточной долговечности. -/
theorem shrink_half (c : Ctx ℕ) {m : ℕ} (h : c.intervalRule = fun _ _ n => n / 2) :
    ∀ k n, c.intervalRule m k n ≤ n := by
  intro k n
  rw [h]
  exact Nat.div_le_self n 2

theorem TEST_bound_six : Bound six ctxFull 4 bindSix := by decide

/-- Помощник тестов: в контексте с материалом D16T у ячейки 4 и выходом петли `loopT` петля
по записи класса 1 — петля случая `caseAdmit`. -/
theorem loop_full (c : Ctx ℕ) (hm : c.materialOf 4 = some "D16T") (hl : c.loopOf = loopT)
    (e : Evidence ℕ) (he : e.envClass = some 1) :
    loopAt c bindSix.loop (c.materialOf 4) e.envClass = some caseAdmit.loop := by
  rw [hm, he]
  show c.loopOf 3 "D16T" 1 = some loopDecay
  rw [hl] <;> exact loopT_ok

theorem mem_issue_full : evIssueCase ∈ ctxFull.evs :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))

/-- Н2: issue report случая — последний по ячейке и единственный под своим номером. -/
theorem TEST_report_ok : reportOK ctxFull 4 bindSix caseAdmit :=
  ⟨by decide, by decide,
    ⟨evIssueCase, mem_issue_full, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide,
    by norm_num [caseAdmit], by norm_num [caseAdmit]⟩

theorem TEST_class_ok : classOK ctxFull 4 bindSix caseAdmit := by decide

/-- v0.3.19: класс решения 1 — выход модели среды при весах MDT-W1 в последней записи. -/
theorem TEST_env_node : envOK ctxFull 4 bindSix caseAdmit :=
  ⟨evIssueCase, mem_issue_full, by decide, by decide, by decide, by decide⟩

/-- Н1: петля случая — выход узла петли для материала D16T и класса решения 1. -/
theorem TEST_loop_node : loopOK ctxFull 4 bindSix caseAdmit :=
  ⟨evIssueCase, mem_issue_full, by decide,
    loop_full ctxFull rfl rfl evIssueCase rfl⟩

/-- Полный допуск: вердикт, привязка, issue report, класс микросреды, история, допуск в
решении, граница, петля из узла, RuleOK правил. Программа ТО в допуск не входит (v0.3.11). -/
theorem TEST_full_admit : FullAdmit six ctxFull 4 bindSix caseAdmit :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    TEST_bound_six, TEST_report_ok, TEST_class_ok,
    by decide, resid_panel _ _ rfl rfl (by decide)
      (by norm_num [caseAdmit, loopDecay, Meas.worst]) rfl, by decide,
    by decide, by decide, by decide,
    dispose_allow ctxFull 4 caseAdmit TEST_case_admit, by decide,
    by decide, by decide, by decide, by decide,
    by decide, shrink_half _ rfl, by decide,
    TEST_loop_node, by decide, TEST_env_node, by decide, by decide, by decide, by decide⟩

/-- R2: осмотр установил класс 2 (застойная влага), модель петли — только для класса 1. -/
def evIssueWet : Evidence ℕ := { evIssueCase with envClass := some 2 }

def ctxWet : Ctx ℕ := { ctxGood with evs := [evStand, evLead12, evIssueWet] }

theorem TEST_full_wrong_class : ¬ FullAdmit six ctxWet 4 bindSix caseAdmit :=
  T_FULL_CLASS six ctxWet 4 bindSix caseAdmit (e := evIssueWet) (k := 2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    rfl rfl rfl (by decide)

/-- R2: класс микросреды не установлен — полного допуска нет. -/
def evIssueNoClass : Evidence ℕ := { evIssueCase with envClass := none }

def ctxNoClass : Ctx ℕ := { ctxGood with evs := [evStand, evLead12, evIssueNoClass] }

theorem TEST_full_no_class : ¬ FullAdmit six ctxNoClass 4 bindSix caseAdmit :=
  T_FULL_NOCLASS six ctxNoClass 4 bindSix caseAdmit (by decide)

/-- R1: оценка глубины ссылается на другой отчёт — полного допуска нет. -/
theorem TEST_full_report_mismatch :
    ¬ FullAdmit six ctxFull 4 bindSix { caseAdmit with report := "IR-OTHER" } :=
  T_FULL_REPORT six ctxFull 4 bindSix _ (by decide)

/-- R4: контрольный осмотр 0,40 ± 0,05 мм согласуется с моделью (потолок 0,55) — допуск
сохраняется. -/
theorem TEST_recheck_keep :
    caseAdmit.recheck [{ value := 2 / 5, tol := 1 / 20 }] = Outcome.allow :=
  T_RECHECK_KEEP caseAdmit _ ((T_OUTCOME_ADMIT caseAdmit).mp TEST_case_admit)
    (by norm_num [obsOK, caseAdmit, loopDecay, Meas.worst])

/-- R4: контрольный осмотр 0,70 ± 0,05 мм выше потолка 0,55 — модель опровергнута, ремонт. -/
theorem TEST_control_refute :
    caseAdmit.recheck [{ value := 7 / 10, tol := 1 / 20 }] = Outcome.repair :=
  T_CONTROL_REFUTE caseAdmit _ (List.mem_singleton_self _)
    (by norm_num [caseAdmit, loopDecay, Meas.worst])

/-- R4: честный осмотр траектории по петле не опровергает модель. -/
theorem TEST_no_false_alarm :
    (trajA 3) - 0 ≤ caseAdmit.depth.worst + caseAdmit.loop.B :=
  T_CONTROL_NO_FALSE_ALARM caseAdmit (by norm_num [LoopCert.ok, caseAdmit, loopDecay]) trajA
    (by norm_num [trajA]) (by norm_num [trajA, caseAdmit]) trajA_step 3
    { value := trajA 3, tol := 0 } (by simp)

/-- Одобрение процедуры двойника ещё не получено (долг к регулятору). -/
def approvalDebt : Debt ℕ :=
  { id := "S_PROC_APPROVAL", cls := .rule, owner := "regulator",
    plan := "approval of DT procedure", origin := some 5 }

def ctxPending : Ctx ℕ := { ctxGood with ledger := [approvalDebt] }

theorem TEST_full_no_approval : ¬ FullAdmit six ctxPending 4 bindSix caseAdmit :=
  T_FULL_PROCEDURE six ctxPending 4 bindSix caseAdmit
    (List.mem_singleton_self approvalDebt) rfl

/-- Метод оценки размера без проверяющих свидетельств — полного допуска нет. -/
theorem TEST_full_sizing_unvalidated :
    ¬ FullAdmit six { ctxGood with evs := [evStand] } 4 bindSix caseAdmit :=
  T_FULL_SIZING six _ 4 bindSix caseAdmit (by decide)

/-- Запись свидетельства без источника не покрывает модель. -/
theorem TEST_atk_nosource :
    ¬ Verdict six { ctxGood with evs := [evStand, { evLead12 with source := "" }] } 4 :=
  T_V_UNCOVERED six _ (by decide : (3 : ℕ) ∈ six.nodes) (by decide) (by decide) reach34

/-- Процедурный узел без роли подписанта — разрыв. -/
theorem TEST_atk_norole :
    ¬ Verdict six
      { ctxGood with st := fun n => if n = 5 then Status.procedural else Status.sound } 4 :=
  T_V_NOROLE six _ (by decide : (5 : ℕ) ∈ six.nodes) (by decide) (by decide) reach54

/-- Процедурный узел с ролью разработчика — вердикт есть. -/
theorem TEST_role_ok :
    Verdict six
      { ctxGood with st := fun n => if n = 5 then Status.procedural else Status.sound,
                     role := fun n => if n = 5 then Role.developer else Role.none } 4 :=
  (T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩

/-- Экземпляр борта: долг типа не теряется. -/
theorem TEST_tail_debt : ¬ Verdict six (tailCtx ctxDebt [] []) 4 :=
  T_V_DEBT six (tailCtx ctxDebt [] []) (d := testDebt) (by decide : (1 : ℕ) ∈ six.nodes)
    (T_TAIL_DEBT ctxDebt [] [] (List.mem_singleton_self testDebt)) rfl reach14

/-- Issue report борта: ссылка на ВС, наработка, источник. -/
def evIssue : Evidence ℕ :=
  { node := 1, kind := .inspection, covers := {3}, value := 9000, finding := none,
    tail := "TEST-TAIL", date := 330, usage := 9000, source := "IR-TEST-001" }

/-- Экземпляр борта: данные осмотра борта закрывают коррозию, не покрытую стендом. -/
theorem TEST_tail_cover :
    Verdict six (tailCtx { ctxGood with evs := [evStand] } [evIssue] []) 4 :=
  (T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩


/-! ### Тесты v0.3.6 (числа и записи ТЕСТОВЫЕ, не норма)

Пункт 2 (осмотры только из программы ТО) снят в v0.3.11: сертификат — граница, не план. -/

/-! Область сертификата: допущение Д3 (полнота цепочки записей) — узел стопки. -/

/-- Д3 принято как допущение, но не внесено в регистр A — полного допуска нет. -/
def ctxLedgerUnreg : Ctx ℕ :=
  { ctxFull with st := fun n => if n = 5 then Status.assumption else Status.sound }

theorem TEST_ledger_unregistered : ¬ FullAdmit six ctxLedgerUnreg 4 bindSix caseAdmit :=
  T_FULL_LEDGER six ctxLedgerUnreg 4 bindSix caseAdmit (by decide) (by decide)

/-- Д3 внесено в регистр A — полный допуск есть, допущение видно в стопке решения. -/
def ctxLedgerReg : Ctx ℕ := { ctxLedgerUnreg with areg := {5} }

theorem TEST_ledger_registered : FullAdmit six ctxLedgerReg 4 bindSix caseAdmit :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    by decide,
    ⟨by decide, by decide,
      ⟨evIssueCase, mem_issue_full, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide,
    by norm_num [caseAdmit], by norm_num [caseAdmit]⟩,
    by decide, by decide,
    resid_panel _ _ rfl rfl (by decide)
      (by norm_num [caseAdmit, loopDecay, Meas.worst]) rfl, by decide, by decide,
    by decide, by decide,
    dispose_allow ctxLedgerReg 4 caseAdmit TEST_case_admit, by decide,
    by decide, by decide, by decide, by decide,
    by decide, shrink_half _ rfl, by decide,
    ⟨evIssueCase, mem_issue_full, by decide,
      loop_full ctxLedgerReg rfl rfl evIssueCase rfl⟩, by decide,
    ⟨evIssueCase, mem_issue_full,
      by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

/-! Пункт 3: память ячейки. -/

/-- История ячейки неизвестна (нет записи исходного состояния) — полного допуска нет. -/
theorem TEST_no_history : ¬ FullAdmit six ctxBase 4 bindSix caseAdmit :=
  T_HIST_UNKNOWN six ctxBase 4 bindSix caseAdmit (by decide)

/-- Ремонт ячейки 4 борта: коррозия удалена. -/
def evRepair : Evidence ℕ :=
  { node := 1, kind := .repair, covers := ∅, value := 0, finding := none,
    tail := "TEST-TAIL", date := 200, source := "RR-TEST-001", cell := some 4,
    replaced := true, partInit := some 0 }

/-- Новая находка в отремонтированной ячейке — повторное поражение. -/
def ctxRepeat : Ctx ℕ := tailCtx ctxFull [evRepair] []

theorem TEST_repeat_flag : (dispose ctxRepeat 4 caseAdmit).escalate = true :=
  T_REPEAT_FLAG ctxRepeat 4 caseAdmit (by decide)

/-- Прежний ремонт — замена (день 200), класс среды установлен осмотром дня 330: допуск с
флагом CPCP. -/
theorem TEST_repeat_replaced_admit : FullAdmit six ctxRepeat 4 bindSix caseAdmit :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    by decide,
    ⟨by decide, by decide,
      ⟨evIssueCase, List.mem_append_left _ mem_issue_full, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩, by decide, by norm_num [caseAdmit], by norm_num [caseAdmit]⟩,
    by decide, by decide, resid_panel _ _ rfl rfl (by decide)
      (by norm_num [caseAdmit, loopDecay, Meas.worst]) rfl,
    by decide, by decide, by decide, by decide,
    dispose_allow ctxRepeat 4 caseAdmit TEST_case_admit, by decide, by decide, by decide,
    by decide, by decide,
    by decide, shrink_half _ rfl, by decide,
    ⟨evIssueCase, List.mem_append_left _ mem_issue_full, by decide,
      loop_full ctxRepeat rfl rfl evIssueCase rfl⟩, by decide,
    ⟨evIssueCase, List.mem_append_left _ mem_issue_full,
      by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

/-- Прежний ремонт по SRM: снято 0,2 мм (день 200). Случай с текущей толщиной: потеря
материала 0,35 + 0,20 + 0,20 ≤ 1 мм — остаточная долговечность 5000 циклов. -/
def evBlend : Evidence ℕ := { evRepair with replaced := false, removed := 1 / 5 }

def ctxBlend : Ctx ℕ := tailCtx ctxFull [evBlend] []

def caseBlend : DamageCase := { caseAdmit with removed := 1 / 5 }

theorem TEST_case_blend : caseBlend.outcome = Outcome.allow :=
  (T_OUTCOME_ADMIT caseBlend).mpr
    (by norm_num [DamageCase.admitOK, LoopCert.ok, Meas.worst, caseBlend, caseAdmit, loopDecay])

theorem TEST_blend_thick : thickOK ctxBlend 4 caseBlend := by
  refine ⟨by norm_num [caseBlend, caseAdmit], by norm_num [caseBlend, caseAdmit], ?_⟩
  intro r hr hk ht hc
  simp only [ctxBlend, ctxFull, ctxBase, tailCtx, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((hr | hr | hr | hr | hr) | hr) | hr <;> subst hr <;> first
    | (exact absurd hk (by decide))
    | (right; norm_num [evBlend, evRepair, caseBlend, caseAdmit])

theorem TEST_blend_allow : residOK ctxBlend 4 bindSix caseBlend :=
  resid_panel _ _ rfl rfl (by decide)
    (by norm_num [caseBlend, caseAdmit, loopDecay, Meas.worst]) rfl

/-- Атака: снятый материал не учтён (случай с полным допуском 1 мм) — допуска нет. -/
theorem TEST_atk_removed_ignored : ¬ FullAdmit six ctxBlend 4 bindSix caseAdmit := by
  apply T_FULL_THICK
  rintro ⟨-, -, h⟩
  have := h evBlend (List.mem_append_right _ (List.mem_singleton_self _)) rfl rfl rfl
  rcases this with ⟨r', hr', hk, -, -, hrep, -⟩ | hle
  · simp only [ctxBlend, ctxFull, ctxBase, tailCtx, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr'
    rcases hr' with ((hr' | hr' | hr' | hr' | hr') | hr') | hr' <;> subst hr' <;>
      first | exact absurd hk (by decide) | exact absurd hrep (by decide)
  · norm_num [evBlend, evRepair, caseAdmit] at hle

/-- Запас исчерпан: снято 1 мм — остаточная долговечность 0, допуска нет. -/
theorem TEST_atk_blend_exhausted :
    ¬ FullAdmit six ctxBlend 4 bindSix { caseAdmit with resid := 0, removed := 1 } := by
  apply T_FULL_THICK
  rintro ⟨-, h, -⟩
  norm_num at h

/-- Предохранитель: ремонт в день 400 позже последнего осмотра с классом среды (день 330) —
класс заново не установлен, допуска нет. -/
theorem TEST_atk_class_stale :
    ¬ FullAdmit six (tailCtx ctxFull [{ evRepair with date := 400 }] []) 4 bindSix caseAdmit :=
  T_FULL_CLASS_STALE six _ 4 bindSix caseAdmit (by decide)

/-- После замены прежние выборки по SRM не учитываются: снято 0,2 мм (день 100), затем
замена (день 200) — текущая толщина полная. -/
theorem TEST_replacement_resets :
    thickOK (tailCtx ctxFull [{ evBlend with date := 100 }, evRepair] []) 4 caseAdmit := by
  refine ⟨by norm_num [caseAdmit], by norm_num [caseAdmit], ?_⟩
  intro r hr hk ht hc
  simp only [ctxFull, ctxBase, tailCtx, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((hr | hr | hr | hr | hr) | hr) | hr | hr <;> subst hr <;> first
    | (exact absurd hk (by decide))
    | (left; exact ⟨evRepair, by simp [tailCtx], rfl, rfl, rfl, rfl, by decide, by decide⟩)
    | (right; norm_num [evRepair, caseAdmit])

/-- Ремонт той же ячейки на другом борту — не повторение на этом борту. -/
def ctxRepairOther : Ctx ℕ := tailCtx ctxFull [{ evRepair with tail := "TEST-TAIL-2" }] []

theorem TEST_repair_other_tail : ¬ repeatC ctxRepairOther 4 caseAdmit := by decide

/-- Атака: запись допуска, заявляющая покрытие модели коррозии, моделью не засчитывается. -/
def evAdmitFake : Evidence ℕ :=
  { node := 1, kind := .dtAdmit, covers := {3}, value := 1000000, finding := none,
    tail := "TEST-TAIL", source := "DT-ADM-FAKE", cell := some 4 }

theorem TEST_atk_history_cover :
    ¬ Verdict six { ctxGood with evs := [evStand, evAdmitFake] } 4 :=
  T_V_UNCOVERED six _ (by decide : (3 : ℕ) ∈ six.nodes) (by decide) (by decide) reach34

/-! Пункт 5: нет самопродления. -/

/-- Прежний допуск двойника по ячейке 4 на той же стопке. -/
def evAdmitSelf : Evidence ℕ :=
  { node := 1, kind := .dtAdmit, covers := ∅, value := 0, finding := none,
    tail := "TEST-TAIL", date := 330, source := "DT-ADM-001", cell := some 4,
    stack := {0, 1, 2, 3, 4, 5} }

/-- На плановом осмотре — та же модель на новых данных: нового допуска нет. -/
theorem TEST_no_self_renew :
    ¬ FullAdmit six (tailCtx ctxFull [evAdmitSelf] []) 4 bindSix caseAdmit :=
  T_NO_SELF_RENEW six _ 4 bindSix caseAdmit (by decide)

/-- Запись допуска, порождённая решением: повторного допуска на том же графе нет. -/
theorem TEST_derived_no_renew :
    ¬ FullAdmit six (afterAdmit six ctxFull 4 bindSix caseAdmit "DT-ADM-002")
      4 bindSix caseAdmit :=
  T_DERIVED_NO_RENEW six ctxFull 4 bindSix bindSix caseAdmit caseAdmit "DT-ADM-002"
    rfl

/-- Прежний допуск был выдан без узла 2; теперь узел 2 — анализ разработчика. -/
def evAdmitPrior : Evidence ℕ := { evAdmitSelf with stack := {0, 1, 3, 4, 5} }

def ctxRenew : Ctx ℕ :=
  { tailCtx ctxFull [evAdmitPrior] [] with
    role := fun n => if n = 2 then Role.developer else Role.none }

theorem TEST_renew_ok : renewOK six ctxRenew 4 caseAdmit := by decide

/-- Непустота: продление через разработчика даёт полный допуск. -/
theorem TEST_full_renewed : FullAdmit six ctxRenew 4 bindSix caseAdmit :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    by decide,
    ⟨by decide, by decide,
      ⟨evIssueCase, List.mem_append_left _ mem_issue_full, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩, by decide, by norm_num [caseAdmit], by norm_num [caseAdmit]⟩,
    by decide, by decide, resid_panel _ _ rfl rfl (by decide)
      (by norm_num [caseAdmit, loopDecay, Meas.worst]) rfl,
    by decide, by decide, by decide,
    TEST_renew_ok,
    dispose_allow ctxRenew 4 caseAdmit TEST_case_admit, by decide,
    by decide, by decide, by decide, by decide,
    by decide, shrink_half _ rfl, by decide,
    ⟨evIssueCase, List.mem_append_left _ mem_issue_full, by decide,
      loop_full ctxRenew rfl rfl evIssueCase rfl⟩, by decide,
    ⟨evIssueCase, List.mem_append_left _ mem_issue_full,
      by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

/-- Новая запись лидеров (новый источник): 14 000 циклов без замечаний. -/
def evLeadNew : Evidence ℕ :=
  { node := 1, kind := .leaders, covers := {2, 3}, value := 14000, finding := none,
    source := "TEST-LEAD-14" }

def ctxLead : Ctx ℕ := { ctxGood with evs := [evStand, evLead12, evLeadNew] }

def lifeLead : LifeCert := { lifeGood with proven := 14000 }

/-- Наработка лидеров продлевает ресурс 12 000 → 14 000 как новое свидетельство. -/
theorem TEST_extend_leaders : ExtOK six ctxGood lifeGood six ctxLead lifeLead 4 :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    by decide, fun _ => by decide⟩

/-- Атака: «новая запись лидеров» от узла-изделия (не свидетельство) — не основание. -/
def evLeadForged : Evidence ℕ := { evLeadNew with node := 4 }

theorem TEST_atk_forged_ground : ¬ newGround six ctxGood six
    { ctxGood with evs := [evStand, evLead12, evLeadForged] } 4 := by decide

/-- Те же числа от осмотра борта (новые данные для той же модели). -/
def evInspNew : Evidence ℕ :=
  { node := 1, kind := .inspection, covers := {2, 3}, value := 14000, finding := none,
    tail := "TEST-TAIL", source := "IR-TEST-014" }

def ctxInsp : Ctx ℕ := { ctxGood with evs := [evStand, evLead12, evInspNew] }

/-- Числа продление позволяют... -/
theorem TEST_life_insp_ok : lifeOK six ctxInsp 4 lifeLead := by decide

/-- ...но основания нет: самопродления нет. -/
theorem TEST_atk_self_extend : ¬ ExtOK six ctxGood lifeGood six ctxInsp lifeLead 4 :=
  T_NO_SELF_EXTEND six ctxGood ctxInsp 4 lifeGood lifeLead (by decide) (by decide)

/-- Повтор старой записи лидеров под тем же источником — не новое основание. -/
def ctxLeadDup : Ctx ℕ := { ctxGood with evs := [evStand, evLead12, evLead14] }

theorem TEST_atk_dup_source : ¬ ExtOK six ctxGood lifeGood six ctxLeadDup lifeLead 4 :=
  T_NO_SELF_EXTEND six ctxGood ctxLeadDup 4 lifeGood lifeLead (by decide) (by decide)

/-! ### Тесты v0.3.7 (числа и записи ТЕСТОВЫЕ, не норма)

Пункт 4 (Т2): опровержение метода оценки замером после зачистки. Оценка двойника по ячейке 4
борта TEST-TAIL — 0,30 ± 0,05 мм (худший край 0,35), метод — узел 3. -/

/-- Замер после зачистки: 0,50 ± 0,02 мм — нижний край 0,48 выше худшей оценки 0,35. -/
def evCleanedBad : Evidence ℕ :=
  { node := 1, kind := .cleaned, covers := ∅, value := 0, finding := none,
    tail := "TEST-TAIL", date := 331, usage := 9000, source := "CL-TEST-001", cell := some 4,
    depth := some { value := 1 / 2, tol := 1 / 50 } }

/-- Опровержение записано в цепочку типа (эскалация разработчику и регулятору). -/
def ctxRefuted : Ctx ℕ := tailCtx ctxFull [evCleanedBad] []

theorem TEST_refuted : refutedAt ctxRefuted 3 4 := Or.inl
  ⟨evCleanedBad, List.mem_append_right _ (List.mem_singleton_self _),
    evIssueCase,
    List.mem_append_left _ mem_issue_full,
    rfl, by decide, rfl, rfl, rfl, rfl, rfl, by decide,
    by change caseAdmit.depth.worst < (1 / 2 : ℚ) - 1 / 50
       norm_num [caseAdmit, Meas.worst]⟩

/-- На борту, где сделан замер, допуска нет, хотя всё остальное допуск позволяет. -/
theorem TEST_refuted_no_admit : ¬ FullAdmit six ctxRefuted 4 bindSix caseAdmit :=
  T_FULL_REFUTED six ctxRefuted 4 bindSix caseAdmit TEST_refuted

/-- Другой борт парка (TEST-TAIL-B): собственный issue report и исходное состояние ячейки. -/
def caseB : DamageCase := { caseAdmit with tail := "TEST-TAIL-B", report := "IR-B-001" }

def evIssueB : Evidence ℕ :=
  { evIssueCase with tail := "TEST-TAIL-B", source := "IR-B-001" }

def evBaselineB : Evidence ℕ :=
  { evBaseline with tail := "TEST-TAIL-B", source := "BL-B-001" }

/-- До опровержения борт B допуск получает. -/
theorem TEST_fleet_before :
    FullAdmit six (tailCtx ctxFull [evIssueB, evBaselineB] []) 4 bindSix caseB :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    by decide,
    ⟨by decide, by decide,
      ⟨evIssueB, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩, by decide, by norm_num [caseB, caseAdmit], by norm_num [caseB, caseAdmit]⟩,
    by decide, by decide, resid_panel _ _ rfl rfl (by decide)
      (by norm_num [caseB, caseAdmit, loopDecay, Meas.worst]) rfl,
    by decide, by decide, by decide, by decide,
    dispose_allow _ 4 caseB TEST_case_admit, by decide,
    by decide, by decide, by decide, by decide,
    by decide, shrink_half _ rfl, by decide,
    ⟨evIssueB, List.mem_append_right _ List.mem_cons_self, by decide,
      loop_full (tailCtx ctxFull [evIssueB, evBaselineB] []) rfl rfl evIssueB rfl⟩, by decide,
    ⟨evIssueB, List.mem_append_right _ List.mem_cons_self,
      by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

/-- После опровержения на борту TEST-TAIL — допуска на борту B нет (схлопывание по парку). -/
theorem TEST_refuted_fleet :
    ¬ FullAdmit six (tailCtx ctxRefuted [evIssueB, evBaselineB] []) 4 bindSix caseB :=
  T_FULL_REFUTED_FLEET six ctxRefuted bindSix 4 TEST_refuted _ _ caseB

/-- Честный замер честного метода не опровергает: истинная глубина 0,30 мм. -/
theorem TEST_honest_measure :
    ¬ refutes (some caseAdmit.depth) (some { value := 3 / 10, tol := 1 / 50 }) :=
  T_REFUTE_NO_FALSE_ALARM _ _ (3 / 10) (by norm_num [caseAdmit]) (by norm_num)

/-- Атака: замер другой ячейки метод не опровергает. -/
theorem TEST_atk_refute_other_cell :
    ¬ refutedAt (tailCtx ctxFull [{ evCleanedBad with cell := some 2 }] []) 3 4 :=
    by decide

/-- Атака: замер другого борта по оценке этого борта метод не опровергает. -/
theorem TEST_atk_refute_other_tail :
    ¬ refutedAt (tailCtx ctxFull [{ evCleanedBad with tail := "TEST-TAIL-B" }] []) 3 4 :=
    by decide

/-- Замер после полёта (наработка 9800 против 9000): рост повреждения возможен — метод по
парку не опровергнут (решение случая пересматривается контрольным осмотром). -/
theorem TEST_atk_refute_after_flight :
    ¬ refutedAt (tailCtx ctxFull [{ evCleanedBad with usage := 9800 }] []) 3 4 :=
    by decide

/-- Атака: issue report без указания метода — оценка неопровержима, допуска нет. -/
theorem TEST_atk_report_no_method :
    ¬ FullAdmit six { ctxBase with evs := [evStand, evLead12, { evIssueCase with method := none },
      evBaseline] } 4 bindSix caseAdmit :=
  T_FULL_REPORT six _ 4 bindSix caseAdmit (by decide)

/-- Атака: замер без источника не опровергает (и не засчитывается). -/
theorem TEST_atk_refute_nosource :
    ¬ refutedAt (tailCtx ctxFull [{ evCleanedBad with source := "" }] []) 3 4 :=
    by decide

/-! Пункт 6: конструктивный признак ячейки (0 — гладкая обшивка, 7 — отверстие под крепёж). -/

theorem TEST_feature_ok : featureOK ctxFull 4 bindSix := by decide

/-- Признаки ячейки неизвестны — допуска нет. -/
theorem TEST_feature_unknown :
    ¬ FullAdmit six { ctxFull with featuresOf := fun _ => none } 4 bindSix caseAdmit :=
  T_FULL_FEATURE_UNKNOWN six _ 4 bindSix caseAdmit rfl

/-- В ячейке отверстие; модели — только для гладкой обшивки. -/
def ctxHole : Ctx ℕ := { ctxFull with featuresOf := fun _ => some {0, 7} }

theorem TEST_feature_hole : ¬ FullAdmit six ctxHole 4 bindSix caseAdmit :=
  T_FULL_FEATURE_OUT six ctxHole 4 bindSix caseAdmit (S := {0, 7}) (k := 7) rfl (by decide)
    (Or.inl (by decide))

/-- Модель петли покрывает отверстие, модель прочности — нет: допуска нет. -/
def ctxHoleLoop : Ctx ℕ :=
  { ctxHole with modelFeatures := fun n => if n = 3 then {0, 7} else if n = 2 then {0} else ∅ }

theorem TEST_feature_strength_gap : ¬ FullAdmit six ctxHoleLoop 4 bindSix caseAdmit :=
  T_FULL_FEATURE_OUT six ctxHoleLoop 4 bindSix caseAdmit (S := {0, 7}) (k := 7) rfl (by decide)
    (Or.inr (by decide))

/-! Атаки на 0.3.6. -/

/-- Исходное состояние без источника — история неизвестна. -/
theorem TEST_atk_baseline_nosource :
    ¬ FullAdmit six (tailCtx ctxBase [{ evBaseline with source := "" }] []) 4 bindSix
      caseAdmit :=
  T_HIST_UNKNOWN six _ 4 bindSix caseAdmit (by decide)

/-- Исходное состояние другого борта — история этого борта неизвестна. -/
theorem TEST_atk_baseline_other_tail :
    ¬ FullAdmit six (tailCtx ctxBase [evBaselineB] []) 4 bindSix caseAdmit :=
  T_HIST_UNKNOWN six _ 4 bindSix caseAdmit (by decide)

/-- Ремонт другой ячейки того же борта — не повторение по ячейке 4. -/
theorem TEST_atk_repair_other_cell :
    ¬ repeatC (tailCtx ctxFull [{ evRepair with cell := some 2 }] []) 4 caseAdmit := by decide

/-- Допуск другого борта не перекрывает прежний допуск этого борта: продления нет. -/
theorem TEST_atk_renew_by_other_tail :
    ¬ FullAdmit six (tailCtx (tailCtx ctxFull [evAdmitSelf] [])
      [{ evAdmitSelf with tail := "TEST-TAIL-B", stack := ∅ }] []) 4 bindSix caseAdmit :=
  T_NO_SELF_RENEW six _ 4 bindSix caseAdmit (by decide)

/-! ### Тесты v0.3.8: допуск SRM детали и критические сечения (ТЕСТОВЫЕ данные).
Ячейка 4 — деталь PANEL-1 (допуск 1 мм); у соседней детали PANEL-2 допуск 2 мм. -/

theorem TEST_allow_ok : residOK ctxFull 4 bindSix caseAdmit :=
  resid_panel _ _ rfl rfl (by decide)
      (by norm_num [caseAdmit, loopDecay, Meas.worst]) rfl

/-- Атака: ячейку привязали к соседней детали (8000 циклов при случае с 5000) — допуска нет. -/
theorem TEST_atk_neighbor_allow :
    ¬ FullAdmit six { ctxFull with partOf := fun _ => some "PANEL-2" } 4 bindSix caseAdmit :=
  T_FULL_RESID_MISMATCH six _ 4 bindSix caseAdmit (p := "PANEL-2") rfl (by decide)
    (residT_panel2 (by norm_num [caseAdmit, loopDecay, Meas.worst])) (by decide)

/-- Атака: в случае взята остаточная долговечность не той детали (8000 циклов) для PANEL-1. -/
theorem TEST_atk_wrong_allow :
    ¬ FullAdmit six ctxFull 4 bindSix { caseAdmit with resid := 8000 } :=
  T_FULL_RESID_MISMATCH six ctxFull 4 bindSix _ (p := "PANEL-1") rfl (by decide)
    (residT_panel1 (by norm_num [caseAdmit, loopDecay, Meas.worst])) (by decide)

/-- Деталь ячейки неизвестна — допуска нет. -/
theorem TEST_part_unknown :
    ¬ FullAdmit six { ctxFull with partOf := fun _ => none } 4 bindSix caseAdmit :=
  T_FULL_PART_UNKNOWN six _ 4 bindSix caseAdmit rfl

/-- Ячейка в критическом сечении с ограниченным ресурсом — допуска нет. -/
theorem TEST_critical :
    ¬ FullAdmit six { ctxFull with critical := fun _ => some true } 4 bindSix caseAdmit :=
  T_FULL_CRITICAL six _ 4 bindSix caseAdmit (by decide)

/-- Неизвестно, критическое ли сечение, — допуска нет. -/
theorem TEST_critical_unknown :
    ¬ FullAdmit six { ctxFull with critical := fun _ => none } 4 bindSix caseAdmit :=
  T_FULL_CRITICAL six _ 4 bindSix caseAdmit (by decide)

/-! ### Тесты v0.3.9: разделимость доминирующих питтингов (ТЕСТОВЫЕ данные).
На том же борту — второй доминирующий питтинг в ячейке 5. -/

def evIssueNear : Evidence ℕ := { evIssueCase with cell := some 5, source := "IR-TEST-002" }

def ctxNear : Ctx ℕ := tailCtx ctxFull [evIssueNear] []

/-- Цифровое SRM не признаёт питтинги разделимыми — допуска нет. -/
theorem TEST_atk_pits_interact : ¬ FullAdmit six ctxNear 4 bindSix caseAdmit :=
  T_FULL_SEP six ctxNear 4 bindSix caseAdmit (by decide)

/-- Цифровое SRM признаёт питтинги в ячейках 4 и 5 разделимыми — условие выполнено. -/
theorem TEST_pits_separate :
    sepOK { ctxNear with separate := fun _ x y => (x = 4 ∧ y = 5) || (x = 5 ∧ y = 4) } 4
      bindSix caseAdmit := by decide

/-- Питтинг в ячейке 5 (находка в день 330) закрыт ремонтом в день 340 — не мешает. -/
theorem TEST_pit_closed_by_repair :
    sepOK (tailCtx ctxNear [{ evRepair with cell := some 5, date := 340 }] []) 4 bindSix
      caseAdmit := by
  decide

/-- Атака: ремонт ячейки 5 в день 200, новая находка там же в день 330 — старый ремонт её не
закрывает, питтинги взаимодействуют, допуска нет. -/
theorem TEST_atk_old_repair_closes :
    ¬ FullAdmit six (tailCtx ctxNear [{ evRepair with cell := some 5 }] []) 4 bindSix
      caseAdmit :=
  T_FULL_SEP six _ 4 bindSix caseAdmit (by decide)

/-- Атака: находка в ячейке 5 введена без оценки глубины — всё равно учитывается. -/
theorem TEST_atk_pit_no_depth :
    ¬ FullAdmit six (tailCtx ctxFull [{ evIssueNear with depth := none }] []) 4 bindSix
      caseAdmit :=
  T_FULL_SEP six _ 4 bindSix caseAdmit (by decide)

/-- Питтинг другого борта в ячейке 5 не мешает ячейке 4 этого борта. -/
theorem TEST_pit_other_tail :
    sepOK (tailCtx ctxFull [{ evIssueNear with tail := "TEST-TAIL-B" }] []) 4 bindSix
      caseAdmit := by
  decide

/-! ### Тесты v0.3.11 (числа и записи ТЕСТОВЫЕ, не норма)

Случай 12 пятого прогона: замер после полёта выше коридора решения — ошибка модели или
метода. Допуск по ячейке 4 выдан при наработке 9000, день 330; коридор решения
0,35 + 0,20 = 0,55 мм; предел сертификата 2000 циклов / 365 дней. -/

/-- Плановый осмотр после полёта (наработка 9800, день 400): 0,70 ± 0,05 мм — нижний край
0,65 выше коридора 0,55. -/
def evFlightBad : Evidence ℕ :=
  { node := 1, kind := .inspection, covers := ∅, value := 0, finding := none,
    tail := "TEST-TAIL", date := 400, usage := 9800, source := "IR-TEST-020", cell := some 4,
    depth := some { value := 7 / 10, tol := 1 / 20 }, method := some 3 }

def ctxFlight : Ctx ℕ :=
  afterAdmit six (tailCtx ctxFull [evFlightBad] []) 4 bindSix caseAdmit "DT-ADM-010"

/-- Метод решения опровергнут замером после полёта. -/
theorem TEST_flight_refuted : refutedAt ctxFlight bindSix.sizing 4 :=
  T_FLIGHT_REFUTE_METHOD six _ 4 bindSix caseAdmit "DT-ADM-010"
    (m := evFlightBad)
    (List.mem_append_right _ (List.mem_singleton_self _)) (Or.inr rfl) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide)
    (by change caseAdmit.depth.worst + caseAdmit.loop.B < (7 / 10 : ℚ) - 1 / 20
        norm_num [caseAdmit, loopDecay, Meas.worst])

/-- Модель петли решения опровергнута тем же замером. -/
theorem TEST_flight_refuted_loop : refutedAt ctxFlight bindSix.loop 4 :=
  T_FLIGHT_REFUTE_LOOP six _ 4 bindSix caseAdmit "DT-ADM-010"
    (m := evFlightBad)
    (List.mem_append_right _ (List.mem_singleton_self _)) (Or.inr rfl) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide)
    (by change caseAdmit.depth.worst + caseAdmit.loop.B < (7 / 10 : ℚ) - 1 / 20
        norm_num [caseAdmit, loopDecay, Meas.worst])

/-- Блокировка ветки ЦД по парку: на борту B допуска на этом методе нет. -/
theorem TEST_flight_refuted_fleet :
    ¬ FullAdmit six (tailCtx ctxFlight [evIssueB, evBaselineB] []) 4 bindSix caseB :=
  T_FULL_REFUTED_FLEET six ctxFlight bindSix 4 TEST_flight_refuted _ _ caseB

/-- То же через петлю. -/
theorem TEST_flight_refuted_loop_fleet :
    ¬ FullAdmit six (tailCtx ctxFlight [evIssueB, evBaselineB] []) 4 bindSix caseB :=
  T_FULL_REFUTED_LOOP_FLEET six ctxFlight bindSix 4 TEST_flight_refuted_loop _ _ caseB

/-- Честный рост по петле: замер траектории после полёта не выходит за коридор. -/
theorem TEST_flight_honest :
    ¬ exceeds (some (caseAdmit.depth.worst + caseAdmit.loop.B))
      (some { value := trajA 3, tol := 0 }) :=
  T_FLIGHT_NO_FALSE_ALARM caseAdmit (by norm_num [LoopCert.ok, caseAdmit, loopDecay]) trajA
    (by norm_num [trajA]) (by norm_num [trajA, caseAdmit]) trajA_step 3 _ (by simp)

/-- Замер в коридоре (0,50 ± 0,02, нижний край 0,48 ≤ 0,55): рост предсказан, не ошибка. -/
theorem TEST_flight_within :
    ¬ exceeds (some (caseAdmit.depth.worst + caseAdmit.loop.B))
      (some { value := 1 / 2, tol := 1 / 50 }) := by
  change ¬ (caseAdmit.depth.worst + caseAdmit.loop.B < (1 / 2 : ℚ) - 1 / 50)
  norm_num [caseAdmit, loopDecay, Meas.worst]

/-- Контекст борта с записью `x` и допуском по ячейке 4 (наработка 9000, день 330). -/
def ctxAdmX (x : Evidence ℕ) : Ctx ℕ :=
  afterAdmit six (tailCtx ctxFull [x] []) 4 bindSix caseAdmit "DT-ADM-010"

/-- Атака: замер после истечения сертификата (наработка 11 500 > 9000 + 2000) — рост вне
области модели, метод не опровергнут. Issue report самого решения (0,30 ± 0,05) в коридоре. -/
theorem TEST_atk_flight_expired :
    ¬ refutedAt (ctxAdmX { evFlightBad with usage := 11500 }) 3 4 := by
  rintro (h | h | h)
  · exact absurd h (by decide)
  all_goals
    obtain ⟨m, hm, a, ha, hk, hs, hak, -, ht, hc, hu, hu', hd, -, hx⟩ := h
    simp only [ctxAdmX, afterAdmit, tailCtx, ctxFull, ctxBase, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hm ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hak (by decide)
      | (rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd hk (by decide)
          | exact absurd ht (by decide)
          | exact absurd hu' (by decide)
          | (simp only [exceeds, admitRecord, evIssueCase] at hx
             norm_num [caseAdmit, loopDecay, Meas.worst] at hx))

/-- Атака: замер без источника не опровергает. -/
theorem TEST_atk_flight_nosource :
    ¬ refutedAt (ctxAdmX { evFlightBad with source := "" }) 3 4 := by
  rintro (h | h | h)
  · exact absurd h (by decide)
  all_goals
    obtain ⟨m, hm, a, ha, hk, hs, hak, -, ht, hc, hu, hu', hd, -, hx⟩ := h
    simp only [ctxAdmX, afterAdmit, tailCtx, ctxFull, ctxBase, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hm ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hak (by decide)
      | (rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd hk (by decide)
          | exact absurd hs (by decide)
          | exact absurd ht (by decide)
          | (simp only [exceeds, admitRecord, evIssueCase] at hx
             norm_num [caseAdmit, loopDecay, Meas.worst] at hx))

/-- Атака: замер другого борта по допуску этого борта не опровергает. -/
theorem TEST_atk_flight_other_tail :
    ¬ refutedAt (ctxAdmX { evFlightBad with tail := "TEST-TAIL-B" }) 3 4 := by
  rintro (h | h | h)
  · exact absurd h (by decide)
  all_goals
    obtain ⟨m, hm, a, ha, hk, hs, hak, -, ht, hc, hu, hu', hd, -, hx⟩ := h
    simp only [ctxAdmX, afterAdmit, tailCtx, ctxFull, ctxBase, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hm ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hak (by decide)
      | (rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd hk (by decide)
          | exact absurd ht (by decide)
          | (simp only [exceeds, admitRecord, evIssueCase] at hx
             norm_num [caseAdmit, loopDecay, Meas.worst] at hx))

/-! Участок блокировки и вид коррозии (v0.3.11). Зона 4 — материал D16T, признак 0;
зона 2 — материал 1163. -/

/-- Опровержение в зоне D16T не блокирует зону другого материала. -/
theorem TEST_flight_narrow : ¬ refutedAt ctxFlight 3 2 := by decide

theorem TEST_slice_narrow : ¬ sliceM ctxFull 4 2 ∧ ∀ k : ℕ, ¬ sliceL ctxFull (some k) 4 2 :=
  T_SLICE_NARROW ctxFull (p := "D16T") (q := "1163") (S := {0}) rfl rfl rfl (by decide)

/-- Материал зоны ошибки неизвестен — участок не сужается: блокируется и зона 2. -/
def ctxNoMatX : Ctx ℕ := { tailCtx ctxFull [evFlightBad] [] with materialOf := fun _ => none }

theorem TEST_slice_unknown_blocks :
    refutedAt (afterAdmit six ctxNoMatX 4 bindSix caseAdmit "DT-ADM-010")
      3 2 :=
  T_FLIGHT_REFUTE_METHOD six _ 4 bindSix caseAdmit "DT-ADM-010"
    (m := evFlightBad)
    (List.mem_append_right _ (List.mem_singleton_self _)) (Or.inr rfl) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (T_SLICE_UNKNOWN ctxNoMatX rfl 2).1
    (by change caseAdmit.depth.worst + caseAdmit.loop.B < (7 / 10 : ℚ) - 1 / 20
        norm_num [caseAdmit, loopDecay, Meas.worst])

/-- Материал зоны решения неизвестен — допуска нет (контекст И). -/
theorem TEST_full_material_unknown :
    ¬ FullAdmit six { ctxFull with materialOf := fun _ => none } 4 bindSix caseAdmit :=
  T_FULL_MATERIAL_UNKNOWN six _ 4 bindSix caseAdmit rfl

/-- Issue report указывает другой вид коррозии (1 — общая) — механизм без канона, допуска нет. -/
def ctxOtherType : Ctx ℕ :=
  { ctxFull with evs := [evStand, evLead12, { evIssueCase with ctype := some 1 }, evBaseline] }

theorem TEST_full_type_other : ¬ FullAdmit six ctxOtherType 4 bindSix caseAdmit :=
  T_FULL_TYPE six _ 4 bindSix caseAdmit (by decide)

/-- Вид коррозии в issue report не указан — допуска нет. -/
def ctxNoType : Ctx ℕ :=
  { ctxFull with evs := [evStand, evLead12, { evIssueCase with ctype := none }, evBaseline] }

theorem TEST_full_type_missing : ¬ FullAdmit six ctxNoType 4 bindSix caseAdmit :=
  T_FULL_TYPE six _ 4 bindSix caseAdmit (by decide)

/-! ### Тесты v0.3.13: класс среды (числа и записи ТЕСТОВЫЕ, не норма)

В тестовом графе модель класса среды — узел 3 (тот же, что метод и петля: тестовое
упрощение). Класс в issue report `evIssueCase` выдан этим узлом. -/

/-- Модель класса среды висит долгом sorry_fw (мастер-ЦД, 0.4). -/
def envDebt : Debt ℕ :=
  { id := "S_ENV_CLASS", cls := .futureWork, owner := "master-DT",
    plan := "class model of digital CPCP, canon 0.4", origin := some 3 }

/-- Пока модель класса среды висит долгом, полного допуска нет. -/
theorem TEST_env_class_debt :
    ¬ FullAdmit six { ctxFull with ledger := [envDebt] } 4 bindSix caseAdmit :=
  T_FULL_ENVIRONMENT six _ 4 bindSix caseAdmit (List.mem_singleton_self envDebt) rfl

/-- Атака: класс среды установлен только осмотром, без модели мастер-ЦД. -/
def ctxInspClass : Ctx ℕ :=
  { ctxFull with evs := [evStand, evLead12, { evIssueCase with classBy := none }, evBaseline] }

theorem TEST_atk_class_by_inspection : ¬ FullAdmit six ctxInspClass 4 bindSix caseAdmit :=
  T_FULL_CLASS_SOURCE six _ 4 bindSix caseAdmit (by decide)

/-! ### Тесты v0.3.15: граница выводится (ТЕСТОВЫЕ данные). Класс элемента ячейки 4 — 1;
правило интервала — половина остаточной долговечности (5000 → 2500 циклов); календарная
область петли — 365 дней. -/

/-- Непустота К14: при полном допуске граница выведена. -/
theorem TEST_full_boundary :
    caseAdmit.maxCycles ≤ caseAdmit.resid ∧ residOK ctxFull 4 bindSix caseAdmit ∧
      caseAdmit.maxDays ≤ ctxFull.modelDays bindSix.loop :=
  T_FULL_BOUNDARY six ctxFull 4 bindSix caseAdmit TEST_full_admit

/-- Правило интервала по живучести висит долгом sorry_rul — полного допуска нет. -/
def intervalDebt : Debt ℕ :=
  { id := "S_DT_INTERVAL", cls := .rule, owner := "canon owner",
    plan := "damage-tolerance interval rule for established damage from the norm",
    origin := some 5 }

theorem TEST_interval_debt :
    ¬ FullAdmit six { ctxFull with ledger := [intervalDebt] } 4 bindSix caseAdmit :=
  T_FULL_INTERVAL six _ 4 bindSix caseAdmit (List.mem_singleton_self intervalDebt) rfl

/-- Класс элемента ячейки неизвестен — полного допуска нет. -/
theorem TEST_elem_unknown :
    ¬ FullAdmit six { ctxFull with elemClass := fun _ => none } 4 bindSix caseAdmit :=
  T_FULL_ELEM_UNKNOWN six _ 4 bindSix caseAdmit rfl

/-- Для класса элемента 2 правило нормой не задано — полного допуска нет. -/
theorem TEST_elem_out :
    ¬ FullAdmit six { ctxFull with elemClass := fun _ => some 2 } 4 bindSix caseAdmit :=
  T_FULL_ELEM_OUT six _ 4 bindSix caseAdmit (k := 2) rfl (by decide)

/-- Атака: N = 3000 не больше остаточной долговечности 5000, но больше интервала по правилу
(2500) — полного допуска нет. -/
theorem TEST_atk_interval_long :
    ¬ FullAdmit six ctxFull 4 bindSix { caseAdmit with maxCycles := 3000 } :=
  fun hf => absurd hf.interval (by decide)

/-- Атака: D больше календарной области модели петли (400 > 365) — полного допуска нет. -/
theorem TEST_atk_days_beyond_model :
    ¬ FullAdmit six ctxFull 4 bindSix { caseAdmit with maxDays := 400 } :=
  fun hf => absurd hf.domain (by decide)

/-! ### Тесты v0.3.17: находки проверки G1-2 (ТЕСТОВЫЕ данные). Атаки А1–А4, которые на
0.3.16-rc1 давали полный допуск, теперь его не дают. -/

/-- А1 (Н1): петля «без роста» q = g = B = 0, вписанная в случай. -/
def loopZero : LoopCert := { q := 0, g := 0, B := 0 }

def caseZeroLoop : DamageCase := { caseAdmit with loop := loopZero }

/-- А1: петли «без роста» нет в выходе узла петли — полного допуска нет. -/
theorem TEST_atk_loop_authored : ¬ FullAdmit six ctxFull 4 bindSix caseZeroLoop := by
  apply T_FULL_LOOP_AUTHORED
  intro p k h
  have h' : loopT 3 p k = some loopZero := h
  unfold loopT at h'
  split_ifs at h' <;> norm_num [loopDecay, loopZero] at h'

/-- Н1: класс решения — последняя запись класса. Старая запись класса 2 (день 100) не мешает:
последний класс 1 (день 330), петля из узла есть. -/
def evClassOld : Evidence ℕ :=
  { node := 1, kind := .baseline, covers := ∅, value := 0, finding := none,
    tail := "TEST-TAIL", date := 100, source := "ENV-TEST-001", cell := some 4,
    envClass := some 2, classBy := some 3 }

theorem TEST_class_latest :
    loopOK (tailCtx ctxFull [evClassOld] []) 4 bindSix caseAdmit :=
  ⟨evIssueCase, List.mem_append_left _ mem_issue_full, by decide,
    loop_full (tailCtx ctxFull [evClassOld] []) rfl rfl evIssueCase rfl⟩

/-- Н1: две последние записи класса (день 330) с разными классами — класс решения не
закреплён, петли решения нет. -/
def ctxAmb : Ctx ℕ :=
  { tailCtx ctxFull [{ evClassOld with date := 330 }] [] with
    modelClasses := fun n => if n = 3 then {1, 2} else ∅ }

theorem TEST_atk_class_ambiguous : ¬ FullAdmit six ctxAmb 4 bindSix caseAdmit := by
  intro hf
  obtain ⟨e, he, hcl, -⟩ := hf.loop
  have h : ∀ x ∈ ctxAmb.evs, ¬ classLatest ctxAmb 4 bindSix caseAdmit x := by decide
  exact h e he hcl

/-- А2 (Н2): более поздний осмотр той же ячейки (день 400, 0,60 ± 0,05 мм). -/
def evIssueNewer : Evidence ℕ :=
  { evIssueCase with
    source := "IR-TEST-009", date := 400, usage := 11000,
    depth := some { value := 3 / 5, tol := 1 / 20 }, envClass := none, classBy := none,
    covers := ∅ }

/-- А2: решение по старому report при более позднем осмотре ячейки — полного допуска нет. -/
theorem TEST_atk_stale_report :
    ¬ FullAdmit six (tailCtx ctxFull [evIssueNewer] []) 4 bindSix caseAdmit :=
  T_FULL_REPORT_STALE six _ 4 bindSix caseAdmit (e := evIssueNewer)
    (List.mem_append_right _ (List.mem_singleton_self _)) rfl rfl rfl (by decide) (by decide)

/-- Н2: две записи под одним номером report (исправление без нового номера) — допуска нет. -/
theorem TEST_atk_report_twice :
    ¬ FullAdmit six
      (tailCtx ctxFull [{ evIssueCase with depth := some { value := 3 / 5, tol := 1 / 20 } }]
        []) 4 bindSix caseAdmit :=
  T_FULL_REPORT six _ 4 bindSix caseAdmit (by decide)

/-- А4 (Н4): материал зоны — титановый сплав, вне области метода и петли. -/
def ctxTi : Ctx ℕ := { ctxFull with materialOf := fun n => if n = 4 then some "VT6" else none }

theorem TEST_atk_material_outside : ¬ FullAdmit six ctxTi 4 bindSix caseAdmit :=
  T_FULL_MATERIAL_OUT six ctxTi 4 bindSix caseAdmit (p := "VT6") rfl (Or.inl (by decide))

/-! Н7: доработка конструкции в зоне ячейки 4 (день 300, например дренаж). -/

def evMod : Evidence ℕ :=
  { node := 1, kind := .modified, covers := ∅, value := 0, finding := none,
    tail := "TEST-TAIL", date := 300, source := "SB-TEST-001", cell := some 4 }

/-- Новое исходное состояние ячейки после доработки (день 310). -/
def evBaselineMod : Evidence ℕ := { evBaseline with date := 310, source := "BL-TEST-002" }

/-- Н7: после доработки нет нового исходного состояния ячейки — полного допуска нет. -/
theorem TEST_atk_mod_stale :
    ¬ FullAdmit six (tailCtx ctxFull [evMod] []) 4 bindSix caseAdmit :=
  T_FULL_MOD_STALE six _ 4 bindSix caseAdmit (by decide)

/-- Н7: доработка позже report (день 340) — решение по report до доработки не принимается. -/
theorem TEST_atk_mod_after_report :
    ¬ FullAdmit six (tailCtx ctxFull [{ evMod with date := 340 }, evBaselineMod] []) 4 bindSix
      caseAdmit :=
  T_FULL_REPORT_STALE six _ 4 bindSix caseAdmit (e := { evMod with date := 340 })
    (List.mem_append_right _ List.mem_cons_self) rfl rfl rfl (by decide) (by decide)

def ctxMod : Ctx ℕ := tailCtx ctxFull [evMod, evBaselineMod] []

/-- Непустота Н7: после доработки — новое исходное состояние (день 310), класс среды
(день 330) и report (день 330) позже доработки: полный допуск есть. -/
theorem TEST_mod_admit : FullAdmit six ctxMod 4 bindSix caseAdmit :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    by decide,
    ⟨by decide, by decide,
      ⟨evIssueCase, List.mem_append_left _ mem_issue_full, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩, by decide, by norm_num [caseAdmit], by norm_num [caseAdmit]⟩,
    by decide, by decide, resid_panel _ _ rfl rfl (by decide)
      (by norm_num [caseAdmit, loopDecay, Meas.worst]) rfl,
    by decide, by decide, by decide, by decide,
    dispose_allow ctxMod 4 caseAdmit TEST_case_admit, by decide, by decide, by decide,
    by decide, by decide,
    by decide, shrink_half _ rfl, by decide,
    ⟨evIssueCase, List.mem_append_left _ mem_issue_full, by decide,
      loop_full ctxMod rfl rfl evIssueCase rfl⟩, by decide,
    ⟨evIssueCase, List.mem_append_left _ mem_issue_full,
      by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

/-! ### Тесты v0.3.18: наработка детали в остаточной долговечности (ТЕСТОВЫЕ данные).
Остаточную долговечность цифровое SRM считает от наработки детали: наработка борта в report
минус наработка борта при последней замене детали ячейки. Отработанный ресурс типа (B-12) в
допуск ячейки не входит. -/

/-- Замен не было: наработка детали равна наработке борта (9000). -/
theorem TEST_part_usage : partUsage ctxFull 4 caseAdmit = 9000 := by decide

def ctxReplaced : Ctx ℕ := tailCtx ctxFull [{ evRepair with usage := 6000 }] []

/-- Деталь заменена при наработке борта 6000: наработка детали 3000. -/
theorem TEST_part_after_replace : partUsage ctxReplaced 4 caseAdmit = 3000 := by decide

/-- Атака: остаточная долговечность взята по наработке борта (5000), а деталь заменена при
6000 — по наработке детали 3000 модель даёт 11000 циклов: допуска нет. -/
theorem TEST_atk_tail_usage : ¬ FullAdmit six ctxReplaced 4 bindSix caseAdmit :=
  T_FULL_RESID_MISMATCH six ctxReplaced 4 bindSix caseAdmit (p := "PANEL-1") rfl (by decide)
    (residT_p1 (by norm_num [caseAdmit, loopDecay, Meas.worst]) 3000) (by decide)

/-! Тесты условий полного допуска, у которых не было отдельной атаки (уточнение G1-3). -/

/-- Атака: процедура привязана к узлу-модели, а не к норме — привязки нет, допуска нет. -/
theorem TEST_atk_bound :
    ¬ FullAdmit six ctxFull 4 { bindSix with procedure := 2 } caseAdmit :=
  fun hf => absurd hf.bound (by decide)

/-- Атака: петля без свидетеля затухания — решение «ремонт», допуска нет. -/
theorem TEST_atk_allow : ¬ FullAdmit six ctxFull 4 bindSix caseGrow := by
  intro hf
  have h := T_DISPOSE_ALLOW _ _ _ hf.allow
  rw [TEST_case_grow_repair] at h
  cases h

/-- Атака: правило интервала удлиняет интервал (вдвое) — допуска нет. -/
theorem TEST_atk_shrink :
    ¬ FullAdmit six { ctxFull with intervalRule := fun _ _ n => 2 * n } 4 bindSix caseAdmit :=
  fun hf => absurd (hf.shrink 1 1) (by decide)

/-! ### Тесты v0.3.19: класс среды — выход модели с весами (Н9 G1-3; ТЕСТОВЫЕ данные).
Модель класса среды `envT`: при глобальных весах MDT-W1 ячейка 4 — класс 1, при локальных весах
борта CDT-SPILL — класс 2. -/

/-- Н9: запись допуска несёт класс решения из случая (класс 1), свободного аргумента нет. -/
theorem TEST_record_class :
    (admitRecord six 4 bindSix caseAdmit "DT-ADM-001").envClass = some 1 := rfl

/-- Атака (Н9): в случае класс 2, а последняя запись класса — класс 1: допуска нет. -/
theorem TEST_atk_case_class :
    ¬ FullAdmit six ctxFull 4 bindSix { caseAdmit with envClass := 2 } :=
  T_FULL_CASE_CLASS six _ 4 bindSix _ (by decide)

/-- Локальные веса борта CDT-SPILL: запись класса по-прежнему говорит «класс 1». -/
def ctxSpill : Ctx ℕ :=
  { ctxFull with
    evs := [evStand, evLead12, { evIssueCase with wTail := "CDT-SPILL" }, evBaseline] }

/-- Атака: класс в записи не равен выходу модели среды при весах записи (модель при локальных
весах даёт класс 2) — класс вписан руками, допуска нет. -/
theorem TEST_atk_class_authored : ¬ FullAdmit six ctxSpill 4 bindSix caseAdmit :=
  T_FULL_CLASS_AUTHORED six _ 4 bindSix _ (by decide)

/-- Непустота: при локальных весах CDT-SPILL запись класса 2 — выход модели, и случай с
классом 2 проходит условие класса (локальные веса меняют класс решения). -/
theorem TEST_env_spill :
    envOK { ctxFull with
      evs := [evStand, evLead12, { evIssueCase with wTail := "CDT-SPILL", envClass := some 2 },
        evBaseline] } 4 bindSix { caseAdmit with envClass := 2 } :=
  ⟨{ evIssueCase with wTail := "CDT-SPILL", envClass := some 2 },
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by decide, by decide, by decide, by decide⟩

/-- Атака: в последней записи класса нет версии глобальных весов — допуска нет. -/
theorem TEST_atk_no_weights :
    ¬ FullAdmit six
      { ctxFull with evs := [evStand, evLead12, { evIssueCase with wFleet := "" }, evBaseline] }
      4 bindSix caseAdmit :=
  T_FULL_NO_WEIGHTS six _ 4 bindSix _ (by decide)

/-! ### v0.3.20: находки G1-4 — записи без источника (Н10) и покрытие по роли (Н12) -/

/-- Н10: запись замены детали в ячейке 4 без источника (наработка борта 8000). -/
def evReplGhost : Evidence ℕ := { evRepair with source := "", usage := 8000 }

/-- Н10: замена без источника наработку детали не сбрасывает — остаётся 9000. -/
theorem TEST_repl_ghost : partUsage (tailCtx ctxFull [evReplGhost] []) 4 caseAdmit = 9000 := by
  decide

/-- Н10, контроль: та же замена с источником — наработка детали 1000 (от замены). -/
theorem TEST_repl_honest :
    partUsage (tailCtx ctxFull [{ evRepair with usage := 8000 }] []) 4 caseAdmit = 1000 := by
  decide

/-- Н10: замена с источником при наработке 12000, а report — при 9000: история противоречива,
полного допуска нет (иначе наработка детали обнулилась бы). -/
theorem TEST_atk_repl_late :
    ¬ FullAdmit six (tailCtx ctxFull [{ evRepair with usage := 12000 }] []) 4 bindSix
      caseAdmit :=
  T_FULL_REPL six _ 4 bindSix caseAdmit (by decide)

/-- Н10: ремонт ячейки 5 без источника (день 340) находку там не закрывает. -/
theorem TEST_atk_sep_ghost :
    ¬ sepOK (tailCtx ctxNear [{ evRepair with cell := some 5, date := 340, source := "" }] [])
      4 bindSix caseAdmit := by
  decide

/-- Н10: запись класса без источника (день 335). -/
def evClassGhost (k : ℕ) : Evidence ℕ :=
  { node := 1, kind := .inspection, covers := ∅, value := 0, finding := none,
    tail := "TEST-TAIL", date := 335, cell := some 4, envClass := some k, classBy := some 3,
    wFleet := "MDT-W1" }

/-- Н10: запись класса без источника не может быть последней записью класса. -/
theorem TEST_atk_class_ghost :
    ¬ classLatest (tailCtx ctxFull [evClassGhost 1] []) 4 bindSix caseAdmit
      (evClassGhost 1) := by
  decide

/-- Н10: запись без источника с другим классом позже report всё равно снимает закрепление
класса (ошибка в сторону ремонта) — полного допуска нет. -/
theorem TEST_class_ghost_blocks :
    ¬ FullAdmit six (tailCtx ctxFull [evClassGhost 2] []) 4 bindSix caseAdmit := by
  intro hf
  obtain ⟨e, he, hcl, -⟩ := hf.loop
  have h : ∀ x ∈ (tailCtx ctxFull [evClassGhost 2] []).evs,
      ¬ classLatest (tailCtx ctxFull [evClassGhost 2] []) 4 bindSix caseAdmit x := by
    decide
  exact h e he hcl

/-- Н12: метод оценки «подтверждён» только собственным issue report — замера после зачистки
нет, полного допуска нет. -/
theorem TEST_atk_self_cover :
    ¬ FullAdmit six { ctxFull with evs := [evRecon, evStand, evLead12, evIssueCase, evBaseline] }
      4 bindSix caseAdmit :=
  T_FULL_SIZING_UNCLEANED six _ 4 bindSix caseAdmit (by decide)

/-- Н12: цифровое SRM без записи сверки — полного допуска нет. -/
theorem TEST_atk_srm_unreconciled :
    ¬ FullAdmit six
      { ctxFull with evs := [evSizeVal, evStand, evLead12, evIssueCase, evBaseline] }
      4 bindSix caseAdmit :=
  T_FULL_SRM_UNRECONCILED six _ 4 bindSix caseAdmit (by decide)

/-- Н12: запись сверки без источника не покрывает цифровое SRM. -/
theorem TEST_atk_recon_nosource :
    ¬ coveredBy six
      { ctxFull with
        evs := [evSizeVal, { evRecon with source := "" }, evStand, evLead12, evIssueCase,
          evBaseline] }
      2 EvKind.isReconciled := by
  decide

/-- Н16 G1-5 (решение автора): на место детали поставлена деталь с другого борта с
наработкой 30000 — в 0.3 замена только новой деталью, полного допуска нет. -/
theorem TEST_atk_part_used :
    ¬ FullAdmit six (tailCtx ctxFull [{ evRepair with usage := 8000, partInit := some 30000 }]
      []) 4 bindSix caseAdmit :=
  T_FULL_REPL six _ 4 bindSix caseAdmit (by decide)

/-- Н11: в записи замены не указана наработка устанавливаемой детали — допуска нет. -/
theorem TEST_atk_repl_noinit :
    ¬ FullAdmit six (tailCtx ctxFull [{ evRepair with partInit := none }] []) 4 bindSix
      caseAdmit :=
  T_FULL_REPL six _ 4 bindSix caseAdmit (by decide)

/-- Н13: модель 3 (метод, петля, среда) объявлена заменённой узлом 2, который есть в стопке
ячейки 4, — решение по старой версии не принимается. -/
theorem TEST_atk_superseded :
    ¬ FullAdmit six { ctxFull with supersededBy := fun n => if n = 3 then {2} else ∅ } 4
      bindSix caseAdmit :=
  T_FULL_SUPERSEDED six _ 4 bindSix caseAdmit (3, NodeKind.model) (by decide) 2 (by decide)

/-- Н15 G1-5: новая версия (узел 7) объявлена, но к ячейке не подключена и в графе её нет —
решение по заменённой версии всё равно не принимается (до 0.3.21 это был контроль). -/
theorem TEST_atk_superseded_outside :
    ¬ FullAdmit six { ctxFull with supersededBy := fun n => if n = 3 then {7} else ∅ } 4
      bindSix caseAdmit :=
  T_FULL_SUPERSEDED six _ 4 bindSix caseAdmit (3, NodeKind.model) (by decide) 7 (by decide)

/-- Н14: узел локальных весов ЦД борта не в стопке ячейки — допуска нет. -/
theorem TEST_atk_tail_weights :
    ¬ FullAdmit six ctxFull 4 { bindSix with tailWeights := 7 } caseAdmit :=
  T_FULL_TAIL_WEIGHTS six _ 4 _ caseAdmit (by decide)

/-! ### Тесты v0.3.21: закрытие находок G1-5 (ТЕСТОВЫЕ данные). -/

/-- Уточнение G1-5: долг узла локальных весов ЦД борта в реестре — допуска нет. -/
theorem TEST_atk_tail_weights_debt :
    ¬ FullAdmit six { ctxFull with ledger := [{ testDebt with origin := some 3 }] } 4 bindSix
      caseAdmit :=
  T_FULL_TAIL_WEIGHTS_DEBT six _ 4 bindSix caseAdmit (List.mem_singleton_self _) rfl

/-- Н15: другой узел модели (2) выдал по ячейке класс 2 позже report, замена версии не
объявлена — неясно, какая модель действует: класс не закреплён, допуска нет. -/
def evClassOther : Evidence ℕ :=
  { evClassGhost 2 with classBy := some 2, source := "MDT-OTHER-001" }

theorem TEST_atk_class_other_model :
    ¬ FullAdmit six (tailCtx ctxFull [evClassOther] []) 4 bindSix caseAdmit := by
  intro hf
  obtain ⟨e, he, hcl, -⟩ := hf.loop
  have h : ∀ x ∈ (tailCtx ctxFull [evClassOther] []).evs,
      ¬ classLatest (tailCtx ctxFull [evClassOther] []) 4 bindSix caseAdmit x := by
    decide
  exact h e he hcl

/-- Н17: замена (день 200, наработка 8000) и выборка 0,2 мм (день 150, наработка 8500): по
дате выборка до замены, по наработке — на новой детали. История противоречива — допуска
нет. -/
theorem TEST_atk_disorder :
    ¬ FullAdmit six
      (tailCtx ctxFull [{ evRepair with usage := 8000 },
        { evBlend with date := 150, usage := 8500 }] []) 4 bindSix caseAdmit :=
  T_FULL_DISORDER six _ 4 bindSix caseAdmit (by decide)

/-- Н17, контроль: та же история в согласном порядке (выборка при 7500) непротиворечива. -/
theorem TEST_order_ok :
    orderOK (tailCtx ctxFull [{ evRepair with usage := 8000 },
      { evBlend with date := 150, usage := 7500 }] []) 4 caseAdmit := by
  decide

/-- Н17: исходное состояние ячейки записано позже report (день 340) — решение по report до
него не принимается. -/
theorem TEST_atk_baseline_late :
    ¬ FullAdmit six
      (tailCtx ctxFull [{ evBaseline with date := 340, source := "BL-TEST-LATE" }] []) 4
      bindSix caseAdmit :=
  T_FULL_REPORT_STALE six _ 4 bindSix caseAdmit
    (e := { evBaseline with date := 340, source := "BL-TEST-LATE" })
    (List.mem_append_right _ (List.mem_singleton_self _)) rfl rfl rfl (by decide) (by decide)

/-- Н18: единственная сверка цифрового SRM нашла, что оно менее консервативно бумажного
(замечание) — допуска нет. -/
theorem TEST_atk_srm_finding :
    ¬ FullAdmit six
      { ctxFull with
        evs := [evSizeVal, { evRecon with finding := some 5000 }, evStand, evLead12,
          evIssueCase, evBaseline] } 4 bindSix caseAdmit :=
  T_FULL_SRM_FINDING six _ 4 bindSix caseAdmit (e := { evRecon with finding := some 5000 })
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl (by decide) (by decide)

/-- Н20: погрешность оценки −0,20 мм — худший край ниже оценки, допуска нет. -/
theorem TEST_atk_neg_tol :
    ¬ FullAdmit six ctxFull 4 bindSix
      { caseAdmit with depth := { value := 9 / 10, tol := -1 / 5 } } :=
  T_FULL_NEG_TOL six _ 4 bindSix _ (by norm_num)

/-! ### Тесты v0.3.22: числа SRM и правила интервала — от узла привязки (Н19 G1-5;
ТЕСТОВЫЕ данные). Узел 2 — SRM привязки, узел 7 — старая версия SRM. -/

/-- Две версии цифрового SRM: узел привязки 2 даёт для PANEL-1 3000 циклов, прочие узлы (в
том числе старая версия 7) — 5000, как в случае. -/
def srmTwoNodes : ℕ → String → ℚ → ℕ → Option ℕ :=
  fun m => if m = 2 then fun _ _ _ => some 3000 else residT

/-- Н19: остаточная долговечность случая взята у старой версии SRM (5000), узел привязки
даёт 3000 — допуска нет. -/
theorem TEST_atk_srm_old_node :
    ¬ FullAdmit six { ctxFull with residual := srmTwoNodes } 4 bindSix caseAdmit :=
  T_FULL_RESID_MISMATCH six _ 4 bindSix caseAdmit (p := "PANEL-1") (u := 9000) (r := 3000)
    rfl (by decide) (by decide) (by decide)

/-- Н19: правило интервала узла нормы привязки (5) не задано для класса элемента 1, хотя у
другого узла нормы оно есть, — допуска нет. -/
theorem TEST_atk_rule_other_node :
    ¬ FullAdmit six { ctxFull with ruleClasses := fun m => if m = 5 then ∅ else {1} } 4
      bindSix caseAdmit :=
  T_FULL_ELEM_OUT six _ 4 bindSix caseAdmit (k := 1) rfl (by decide)

/-- Непустота T-FULL-SRM-NODE: при полном допуске число — выход узла SRM привязки (узел 2),
N — по правилу узла нормы привязки (узел 5). -/
theorem TEST_srm_node :
    (∃ p, ctxFull.partOf 4 = some p ∧
      ctxFull.residual 2 p (caseAdmit.depth.worst + caseAdmit.loop.B + caseAdmit.removed)
        (partUsage ctxFull 4 caseAdmit) = some caseAdmit.resid) ∧
    (∃ k, ctxFull.elemClass 4 = some k ∧ k ∈ ctxFull.ruleClasses 5 ∧
      caseAdmit.maxCycles ≤ ctxFull.intervalRule 5 k caseAdmit.resid) :=
  T_FULL_SRM_NODE six ctxFull 4 bindSix caseAdmit TEST_full_admit

end Canon

#print axioms Canon.chainAdj_wf
#print axioms Canon.chainAdj_src
#print axioms Canon.TEST_collapse_chain
#print axioms Canon.TEST_stackOK_chain
#print axioms Canon.TEST_taintC_chain
#print axioms Canon.TEST_local_chain
#print axioms Canon.TEST_debt_chain
#print axioms Canon.TEST_envelope_chain
#print axioms Canon.TEST_limiting_chain
#print axioms Canon.TEST_extend_chain
#print axioms Canon.TEST_guard_chain
#print axioms Canon.TEST_life_wf
#print axioms Canon.TEST_life_debt
#print axioms Canon.TEST_life_safe
#print axioms Canon.TEST_life_no_owner
#print axioms Canon.sixAdj_wf
#print axioms Canon.sixAdj_src
#print axioms Canon.reach04
#print axioms Canon.reach14
#print axioms Canon.reach24
#print axioms Canon.reach34
#print axioms Canon.reach54
#print axioms Canon.TEST_stackOK_six
#print axioms Canon.TEST_verdict_good
#print axioms Canon.TEST_env_good
#print axioms Canon.TEST_life_ok
#print axioms Canon.TEST_life_too_high
#print axioms Canon.TEST_life_zero
#print axioms Canon.TEST_no_stand_verdict
#print axioms Canon.TEST_stand_incomplete
#print axioms Canon.TEST_crack_caps
#print axioms Canon.TEST_atk_uncovered
#print axioms Canon.TEST_atk_fake_evidence
#print axioms Canon.TEST_atk_ungrounded
#print axioms Canon.TEST_atk_root
#print axioms Canon.TEST_atk_leaf
#print axioms Canon.TEST_atk_assume
#print axioms Canon.TEST_assume_registered
#print axioms Canon.TEST_atk_noref
#print axioms Canon.TEST_atk_open
#print axioms Canon.TEST_atk_debt
#print axioms Canon.TEST_atk_ledger
#print axioms Canon.cycAdj_wf
#print axioms Canon.cycAdj_src
#print axioms Canon.TEST_atk_cycle
#print axioms Canon.TEST_atk_drop_crack
#print axioms Canon.TEST_atk_order
#print axioms Canon.TEST_loop_ok
#print axioms Canon.TEST_loop_grow_bad
#print axioms Canon.TEST_case_admit
#print axioms Canon.TEST_permit_admit
#print axioms Canon.trajA_step
#print axioms Canon.TEST_admit_safe_traj
#print axioms Canon.TEST_case_grow_repair
#print axioms Canon.TEST_case_deep_repair
#print axioms Canon.TEST_bound_six
#print axioms Canon.TEST_report_ok
#print axioms Canon.TEST_class_ok
#print axioms Canon.TEST_full_admit
#print axioms Canon.TEST_full_wrong_class
#print axioms Canon.TEST_full_no_class
#print axioms Canon.TEST_full_report_mismatch
#print axioms Canon.TEST_recheck_keep
#print axioms Canon.TEST_control_refute
#print axioms Canon.TEST_no_false_alarm
#print axioms Canon.TEST_full_no_approval
#print axioms Canon.TEST_full_sizing_unvalidated
#print axioms Canon.TEST_atk_nosource
#print axioms Canon.TEST_atk_norole
#print axioms Canon.TEST_role_ok
#print axioms Canon.TEST_tail_debt
#print axioms Canon.TEST_tail_cover
#print axioms Canon.TEST_no_history
#print axioms Canon.TEST_repeat_flag
#print axioms Canon.TEST_repair_other_tail
#print axioms Canon.TEST_atk_history_cover
#print axioms Canon.TEST_no_self_renew
#print axioms Canon.TEST_derived_no_renew
#print axioms Canon.TEST_renew_ok
#print axioms Canon.TEST_full_renewed
#print axioms Canon.TEST_extend_leaders
#print axioms Canon.TEST_life_insp_ok
#print axioms Canon.TEST_atk_self_extend
#print axioms Canon.TEST_atk_dup_source
#print axioms Canon.TEST_atk_forged_ground
#print axioms Canon.TEST_ledger_unregistered
#print axioms Canon.TEST_ledger_registered
#print axioms Canon.TEST_refuted
#print axioms Canon.TEST_refuted_no_admit
#print axioms Canon.TEST_fleet_before
#print axioms Canon.TEST_refuted_fleet
#print axioms Canon.TEST_honest_measure
#print axioms Canon.TEST_atk_refute_other_cell
#print axioms Canon.TEST_atk_refute_other_tail
#print axioms Canon.TEST_atk_refute_nosource
#print axioms Canon.TEST_feature_ok
#print axioms Canon.TEST_feature_unknown
#print axioms Canon.TEST_feature_hole
#print axioms Canon.TEST_feature_strength_gap
#print axioms Canon.TEST_atk_baseline_nosource
#print axioms Canon.TEST_atk_baseline_other_tail
#print axioms Canon.TEST_atk_repair_other_cell
#print axioms Canon.TEST_atk_renew_by_other_tail
#print axioms Canon.TEST_atk_refute_after_flight
#print axioms Canon.TEST_atk_report_no_method
#print axioms Canon.resid_panel
#print axioms Canon.shrink_half
#print axioms Canon.residT_p1
#print axioms Canon.residT_p2
#print axioms Canon.residT_panel1
#print axioms Canon.residT_panel2
#print axioms Canon.TEST_allow_ok
#print axioms Canon.TEST_atk_neighbor_allow
#print axioms Canon.TEST_atk_wrong_allow
#print axioms Canon.TEST_part_unknown
#print axioms Canon.TEST_critical
#print axioms Canon.TEST_critical_unknown
#print axioms Canon.TEST_atk_pits_interact
#print axioms Canon.TEST_pits_separate
#print axioms Canon.TEST_pit_closed_by_repair
#print axioms Canon.TEST_pit_other_tail
#print axioms Canon.TEST_atk_old_repair_closes
#print axioms Canon.TEST_atk_pit_no_depth
#print axioms Canon.TEST_repeat_replaced_admit
#print axioms Canon.TEST_case_blend
#print axioms Canon.TEST_blend_thick
#print axioms Canon.TEST_blend_allow
#print axioms Canon.TEST_atk_removed_ignored
#print axioms Canon.TEST_atk_blend_exhausted
#print axioms Canon.TEST_atk_class_stale
#print axioms Canon.TEST_replacement_resets
#print axioms Canon.TEST_flight_refuted
#print axioms Canon.TEST_flight_refuted_loop
#print axioms Canon.TEST_flight_refuted_fleet
#print axioms Canon.TEST_flight_refuted_loop_fleet
#print axioms Canon.TEST_flight_honest
#print axioms Canon.TEST_flight_within
#print axioms Canon.TEST_atk_flight_expired
#print axioms Canon.TEST_atk_flight_nosource
#print axioms Canon.TEST_atk_flight_other_tail
#print axioms Canon.TEST_flight_narrow
#print axioms Canon.TEST_slice_narrow
#print axioms Canon.TEST_slice_unknown_blocks
#print axioms Canon.TEST_full_material_unknown
#print axioms Canon.TEST_full_type_other
#print axioms Canon.TEST_full_type_missing
#print axioms Canon.TEST_env_class_debt
#print axioms Canon.TEST_atk_class_by_inspection
#print axioms Canon.TEST_full_boundary
#print axioms Canon.TEST_interval_debt
#print axioms Canon.TEST_elem_unknown
#print axioms Canon.TEST_elem_out
#print axioms Canon.TEST_atk_interval_long
#print axioms Canon.TEST_atk_days_beyond_model
#print axioms Canon.confStep_none
#print axioms Canon.confStep_some
#print axioms Canon.capStep_none
#print axioms Canon.capStep_some
#print axioms Canon.confStep_comm
#print axioms Canon.capStep_comm
#print axioms Canon.foldr_perm
#print axioms Canon.capFold_mono
#print axioms Canon.filter_skip
#print axioms Canon.filter_take
#print axioms Canon.filter_none
#print axioms Canon.genRule_ok
#print axioms Canon.testRule_ok
#print axioms Canon.loopT_ok
#print axioms Canon.mem_issue_full
#print axioms Canon.TEST_loop_node
#print axioms Canon.TEST_atk_loop_authored
#print axioms Canon.TEST_class_latest
#print axioms Canon.TEST_atk_class_ambiguous
#print axioms Canon.TEST_atk_stale_report
#print axioms Canon.TEST_atk_report_twice
#print axioms Canon.TEST_atk_material_outside
#print axioms Canon.TEST_atk_mod_stale
#print axioms Canon.TEST_atk_mod_after_report
#print axioms Canon.TEST_mod_admit
#print axioms Canon.loop_full
#print axioms Canon.TEST_part_usage
#print axioms Canon.TEST_part_after_replace
#print axioms Canon.TEST_atk_tail_usage
#print axioms Canon.TEST_atk_bound
#print axioms Canon.TEST_atk_allow
#print axioms Canon.TEST_atk_shrink
#print axioms Canon.TEST_env_node
#print axioms Canon.TEST_record_class
#print axioms Canon.TEST_atk_case_class
#print axioms Canon.TEST_atk_class_authored
#print axioms Canon.TEST_env_spill
#print axioms Canon.TEST_atk_no_weights
#print axioms Canon.TEST_repl_ghost
#print axioms Canon.TEST_repl_honest
#print axioms Canon.TEST_atk_repl_late
#print axioms Canon.TEST_atk_sep_ghost
#print axioms Canon.TEST_atk_class_ghost
#print axioms Canon.TEST_class_ghost_blocks
#print axioms Canon.TEST_atk_self_cover
#print axioms Canon.TEST_atk_srm_unreconciled
#print axioms Canon.TEST_atk_recon_nosource
#print axioms Canon.TEST_atk_part_used
#print axioms Canon.TEST_atk_repl_noinit
#print axioms Canon.TEST_atk_superseded
#print axioms Canon.TEST_atk_superseded_outside
#print axioms Canon.TEST_atk_tail_weights
#print axioms Canon.TEST_atk_tail_weights_debt
#print axioms Canon.TEST_atk_class_other_model
#print axioms Canon.TEST_atk_disorder
#print axioms Canon.TEST_order_ok
#print axioms Canon.TEST_atk_baseline_late
#print axioms Canon.TEST_atk_srm_finding
#print axioms Canon.TEST_atk_neg_tol
#print axioms Canon.TEST_atk_srm_old_node
#print axioms Canon.TEST_atk_rule_other_node
#print axioms Canon.TEST_srm_node
