/-
Copyright (c) 2026 Andrey Bashun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrey Bashun
-/
import Canon.Tests

/-!
# Независимая проверка G1-2: атаки на `canon-core@0.3.16-rc1`

Каждая теорема ниже — контекст, в котором `FullAdmit` выполняется, хотя по смыслу допуск
ложен. Данные — тестовые (граф `six`, контекст `ctxFull`, случай `caseAdmit`).
-/

namespace Canon

/-! ## А1. Числа петли q, g, B — поле случая, не выход узла петли -/

/-- Вписанная руками «петля без роста»: q = g = B = 0. Свидетель затухания формально есть. -/
def loopZero : LoopCert := { q := 0, g := 0, B := 0 }

/-- Тот же питтинг, та же ячейка; петля вписана в случай. -/
def caseZeroLoop : DamageCase := { caseAdmit with loop := loopZero }

theorem G12_case_zero_loop : caseZeroLoop.outcome = Outcome.allow :=
  (T_OUTCOME_ADMIT caseZeroLoop).mpr
    (by norm_num [DamageCase.admitOK, LoopCert.ok, caseZeroLoop, loopZero, caseAdmit])

/-- А1: полный допуск с петлёй, которой нет ни в одном узле. Ничто в `FullAdmit` не связывает
`d.loop` с узлом `b.loop` и классом среды ячейки. -/
theorem G12_atk_loop_authored : FullAdmit six ctxFull 4 bindSix caseZeroLoop :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    TEST_bound_six, T_TAIL_REPORT ctxBase [evBaseline] [] TEST_report_ok, by decide,
    by decide, resid_panel _ _ rfl rfl
      (by norm_num [caseZeroLoop, caseAdmit, loopZero, Meas.worst]) rfl, by decide,
    by decide, by decide, by decide,
    dispose_allow ctxFull 4 caseZeroLoop G12_case_zero_loop, by decide,
    by decide, by decide, by decide, by decide,
    by decide, shrink_half _ rfl, by decide, by decide, by decide⟩

/-! ## А2. Решение по устаревшему issue report -/

/-- Более поздний осмотр той же ячейки того же борта: питтинг 0,60 ± 0,05 мм — глубже
коридора решения 0,55 мм. Класс среды в записи не указан, покрытия моделей нет. -/
def evIssueNewer : Evidence ℕ :=
  { evIssueCase with source := "IR-TEST-009", date := 400, usage := 11000,
    depth := some { value := 3 / 5, tol := 1 / 20 }, envClass := none, classBy := none,
    covers := ∅ }

def ctxStale : Ctx ℕ := tailCtx ctxFull [evIssueNewer] []

/-- А2: случай ссылается на старый report (0,30 мм, наработка 9000), более поздний осмотр
(0,60 мм, наработка 11000) ничего не останавливает. -/
theorem G12_atk_stale_report : FullAdmit six ctxStale 4 bindSix caseAdmit :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    by decide,
    T_TAIL_REPORT ctxFull [evIssueNewer] []
      (T_TAIL_REPORT ctxBase [evBaseline] [] TEST_report_ok), by decide,
    by decide, resid_panel _ _ rfl rfl
      (by norm_num [caseAdmit, loopDecay, Meas.worst]) rfl, by decide,
    by decide, by decide, by decide,
    dispose_allow ctxStale 4 caseAdmit TEST_case_admit, by decide,
    by decide, by decide, by decide, by decide,
    by decide, shrink_half _ rfl, by decide, by decide, by decide⟩

/-- Более поздняя запись достоверно глубже коридора решения: нижний край 0,55 мм, коридор
0,30 + 0,05 + 0,20 = 0,55 мм; верхний край 0,65 мм — за потолком остаточной долговечности. -/
theorem G12_newer_beyond_ceiling :
    caseAdmit.depth.worst + caseAdmit.loop.B < 3 / 5 + 1 / 20 := by
  norm_num [caseAdmit, loopDecay, Meas.worst]

/-! ## А3. Ресурс ячейки поднимают оценки двойника (осмотр без зачистки) -/

/-- Issue report этого борта при наработке 11000: 11000 + 2000 > 12000 — ресурса ячейки нет. -/
def ctxLate : Ctx ℕ :=
  { ctxFull with evs := [evStand, evLead12, { evIssueCase with usage := 11000 }, evBaseline] }

theorem G12_late_no_resource : ¬ cellResOK six ctxLate 4 caseAdmit := by decide

/-- Осмотр без зачистки на другом борте при наработке 20000 (оценка методом двойника, без
замечания), покрывающий прочность и петлю. -/
def evInspHigh : Evidence ℕ :=
  { node := 1, kind := .inspection, covers := {2, 3}, value := 20000, finding := none,
    tail := "TEST-TAIL-7", usage := 20000, source := "IR-TEST-777", method := some 3 }

def ctxLateEst : Ctx ℕ := tailCtx ctxLate [evInspHigh] []

/-- А3: оценка двойника поднимает ресурс ячейки с 12000 до 20000 — допуск проходит. -/
theorem G12_atk_resource_by_estimate : cellResOK six ctxLateEst 4 caseAdmit := by decide

theorem G12_grounds_inspection : EvKind.grounds .inspection = false := rfl

/-! ## А4. Материал зоны не сверяется с областью моделей -/

/-- Та же ячейка, материал — титановый сплав; область моделей по материалу не задана. -/
def ctxTi : Ctx ℕ := { ctxFull with materialOf := fun n => if n = 4 then some "VT6" else none }

/-- А4: полный допуск не зависит от того, какой материал у зоны, лишь бы он был известен. -/
theorem G12_atk_material_outside : FullAdmit six ctxTi 4 bindSix caseAdmit :=
  ⟨(T_V_COMPUTE six _ 4 (by decide)).mpr ⟨by decide, by decide, by decide⟩,
    by decide, T_TAIL_REPORT ctxBase [evBaseline] [] TEST_report_ok, by decide,
    by decide, resid_panel _ _ rfl rfl
      (by norm_num [caseAdmit, loopDecay, Meas.worst]) rfl, by decide,
    by decide, by decide, by decide,
    dispose_allow ctxTi 4 caseAdmit TEST_case_admit, by decide,
    by decide, by decide, by decide, by decide,
    by decide, shrink_half _ rfl, by decide, by decide, by decide⟩

end Canon
