/-
Copyright (c) 2026 Andrey Bashun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrey Bashun
-/
import Canon.Core

/-!
# Canon.Arch v0.3.24 — архитектура канонов и правила склейки

Картину нельзя строить снизу, из одного нижнего канона: нужно правило границы и правила
склейки (решение автора 6 дек после G1-6). Здесь — схема картины: каноны с границей и три
склейки, других нет: последовательно, параллельно, петля.

Канон — компонент схемы. У него выход (что он сертифицирует), входы (числа, которые он берёт
у других канонов; у каждого числа один канон-владелец), вывод внутри границы и строки К/Д/Г.

Правило границы. Канон проверяет у входа только условие склейки, но не то, как владелец
получил число. Атака сначала называет число и его владельца: владелец — другой канон — атака
уходит туда; нарушена склейка — находка склейки; неверен вывод при выполненных склейках и
допущениях — находка канона.

Склейка несёт метку. Что метка обязана проверять, задаёт вид склейки:
* последовательно (выход A — вход B): С1 вид и место (выход узла A нужного вида в стопке
  решения B), С2 действующая версия, С3 свидетельство своей роли с источником, без
  замечания и не выход самого B, С4 область (число в области A и в области моделей B);
* параллельно (A и B рядом): П1 выход одного — не вход другого, П2 каждый объект и механизм
  покрыт каноном, П3 составное решение — все да;
* петля (A → B → A): Л1 разрез по времени — обратное звено несёт только записи прошлых
  решений, свой выход не свидетельство своих моделей, самопродления нет, опровержение
  действует сразу; Л2 сжимающая петля (многомерный сертификат) — 0.5, до неё место исключено.

Кроет:
* К-А1. Принцип шайбы для схемы: составное решение есть тогда и только тогда, когда каждый
  канон схемы дал сертификат и каждая склейка выполнена (T-ARCH-WASHER); отказ называет
  канон или склейку и её вид (T-ARCH-REASON); крах канона или склейки рушит схему
  (T-ARCH-SEAM, T-ARCH-INHERIT).
* К-А2. Канон питтинга 0.3.23 — схема архитектуры (`pitArch`): полный допуск тогда и только
  тогда, когда схема держится (T-PIT-ARCH). 21 условие `FullAdmit` раскладываются без остатка
  (T-PIT-SPLIT): склейка портов (последовательно) — 12, область моделей (С4) — 4, параллель
  ячеек — 1, петля — 3, вывод внутри границы — 1.
* К-А3. Внутри границы питтинга остаётся только вывод (`admitOK`: петля затухает, N не больше
  остаточной долговечности, границы не пусты); безопасность следует из него и Д1, Д2
  (T-PIT-CORE-SAFE). Отказ полного допуска называет склейку схемы (T-PIT-REASON).
* К-А4. Канону питтинга принадлежат только два входа — метод оценки и модель петли; остальные
  узлы привязки — входы от дерева, истории борта, среды, SRM и норм (T-PIT-OWNERS).

Допущения:
* Д-А1. У каждого числа решения один владелец; он объявлен узлом привязки (`Binding`).

Граница (не утверждается):
* Г-А1. Каноны дерева, истории борта, среды, SRM и норм в 0.3 не построены. Их сертификат в
  схеме — истина по построению; их узлы проверяет склейка портов (вид, стопка, версия, роль).
  Сертификат каждого — его собственный канон.
* Г-А2. Что метка несёт условия своего вида, проверено для схемы питтинга (T-PIT-SPLIT), а не
  доказано в общем виде: общая форма условий — 0.4.
* Г-А3. Сжимающая петля (Л2) не сформулирована: 0.5. Критические сечения исключены (К11).
* Г-А4. Несколько механизмов в одной ячейке (Г5) — до канонов других видов отказ (П2).
-/

namespace Canon

/-! ## Схема: каноны и три склейки -/

/-- Вид склейки. Других нет. -/
inductive Joint where
  | seq  -- последовательно: выход первого — вход второго
  | par  -- параллельно: выход одного — не вход другого
  | loop -- петля: прямое звено и обратное
  deriving DecidableEq, Repr

/-- Схема картины: каноны `C` и склейки с метками `L`. -/
inductive Arch (C L : Type) where
  | atom : C → Arch C L
  | seq : L → Arch C L → Arch C L → Arch C L
  | par : L → Arch C L → Arch C L → Arch C L
  | loop : L → Arch C L → Arch C L → Arch C L

/-- Что схема проверяет: сертификат канона и условие склейки по метке. -/
structure Glue (C L : Type) where
  /-- Сертификат канона в своей границе. -/
  cert : C → Prop
  /-- Условие склейки с этой меткой. -/
  seam : L → Prop

/-- Схема держится: каждый канон и каждая склейка. -/
def Arch.holds {C L : Type} (g : Glue C L) : Arch C L → Prop
  | .atom k => g.cert k
  | .seq l a b => Arch.holds g a ∧ g.seam l ∧ Arch.holds g b
  | .par l a b => Arch.holds g a ∧ g.seam l ∧ Arch.holds g b
  | .loop l a b => Arch.holds g a ∧ g.seam l ∧ Arch.holds g b

/-- Шов схемы — что может отказать: канон или склейка (с видом). -/
inductive Seam (C L : Type) where
  | comp : C → Seam C L
  | glue : Joint → L → Seam C L

/-- Шов держится. -/
def Seam.holds {C L : Type} (g : Glue C L) : Seam C L → Prop
  | .comp k => g.cert k
  | .glue _ l => g.seam l

/-- Все швы схемы. -/
def Arch.seams {C L : Type} : Arch C L → List (Seam C L)
  | .atom k => [Seam.comp k]
  | .seq l a b => Seam.glue Joint.seq l :: (Arch.seams a ++ Arch.seams b)
  | .par l a b => Seam.glue Joint.par l :: (Arch.seams a ++ Arch.seams b)
  | .loop l a b => Seam.glue Joint.loop l :: (Arch.seams a ++ Arch.seams b)

/-- T-ARCH-WASHER (К-А1): схема держится тогда и только тогда, когда держится каждый шов —
каждый канон и каждая склейка. Принцип шайбы, поднятый на уровень канонов. -/
theorem T_ARCH_WASHER {C L : Type} (g : Glue C L) (t : Arch C L) :
    Arch.holds g t ↔ ∀ x ∈ Arch.seams t, Seam.holds g x := by
  induction t with
  | atom k =>
    constructor
    · intro h x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · simp at hx
    · intro h
      exact h (Seam.comp k) (List.mem_cons.mpr (Or.inl rfl))
  | seq l a b iha ihb =>
    constructor
    · intro h x hx
      have h' : Arch.holds g a ∧ g.seam l ∧ Arch.holds g b := h
      obtain ⟨ha, hl, hb⟩ := h'
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl
      · rcases List.mem_append.mp hx with hx | hx
        · exact iha.mp ha x hx
        · exact ihb.mp hb x hx
    · intro h
      show Arch.holds g a ∧ g.seam l ∧ Arch.holds g b
      refine ⟨iha.mpr fun x hx => h x ?_, h (Seam.glue Joint.seq l) ?_,
        ihb.mpr fun x hx => h x ?_⟩
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hx)))
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hx)))
  | par l a b iha ihb =>
    constructor
    · intro h x hx
      have h' : Arch.holds g a ∧ g.seam l ∧ Arch.holds g b := h
      obtain ⟨ha, hl, hb⟩ := h'
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl
      · rcases List.mem_append.mp hx with hx | hx
        · exact iha.mp ha x hx
        · exact ihb.mp hb x hx
    · intro h
      show Arch.holds g a ∧ g.seam l ∧ Arch.holds g b
      refine ⟨iha.mpr fun x hx => h x ?_, h (Seam.glue Joint.par l) ?_,
        ihb.mpr fun x hx => h x ?_⟩
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hx)))
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hx)))
  | loop l a b iha ihb =>
    constructor
    · intro h x hx
      have h' : Arch.holds g a ∧ g.seam l ∧ Arch.holds g b := h
      obtain ⟨ha, hl, hb⟩ := h'
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl
      · rcases List.mem_append.mp hx with hx | hx
        · exact iha.mp ha x hx
        · exact ihb.mp hb x hx
    · intro h
      show Arch.holds g a ∧ g.seam l ∧ Arch.holds g b
      refine ⟨iha.mpr fun x hx => h x ?_, h (Seam.glue Joint.loop l) ?_,
        ihb.mpr fun x hx => h x ?_⟩
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hx)))
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hx)))

/-- T-ARCH-SEAM: шов схемы не держится — схема не держится. -/
theorem T_ARCH_SEAM {C L : Type} (g : Glue C L) (t : Arch C L) {x : Seam C L}
    (hx : x ∈ Arch.seams t) (hn : ¬ Seam.holds g x) : ¬ Arch.holds g t :=
  fun h => hn ((T_ARCH_WASHER g t).mp h x hx)

/-- T-ARCH-INHERIT: канон схемы без сертификата рушит схему (наследование краха). -/
theorem T_ARCH_INHERIT {C L : Type} (g : Glue C L) (t : Arch C L) {k : C}
    (hk : Seam.comp k ∈ Arch.seams t) (hn : ¬ g.cert k) : ¬ Arch.holds g t :=
  T_ARCH_SEAM g t hk hn

/-- T-ARCH-REASON (К-А1): отказ схемы называет шов — канон или склейку с её видом. -/
theorem T_ARCH_REASON {C L : Type} (g : Glue C L) (t : Arch C L) (h : ¬ Arch.holds g t) :
    ∃ x ∈ Arch.seams t, ¬ Seam.holds g x := by
  by_contra hn
  push_neg at hn
  exact h ((T_ARCH_WASHER g t).mpr hn)

/-! ## Проверка: канон питтинга 0.3.23 в архитектуре -/

/-- Каноны картины питтинга. `others` — решения по другим ячейкам борта с открытыми
находками. -/
inductive PCanon where
  | tree    -- октантное дерево (мастер-модель)
  | ledger  -- история борта (цепочка записей, Д3)
  | env     -- среда (цифровой CPCP мастер-ЦД, веса ЦД борта)
  | srm     -- прочность, цифровое SRM
  | norm    -- нормы (правило интервала, одобрение процедуры)
  | pitting -- канон питтинга
  | others  -- другие ячейки борта
  deriving DecidableEq, Repr

/-- Входы канона питтинга — узлы привязки (`Binding`). -/
inductive PPort where
  | sizing | strength | loop | procedure | ledger | geometry | environment | interval
  | tailWeights
  deriving DecidableEq, Repr

/-- Правило границы (Д-А1): владелец числа на входе — канон-поставщик. -/
def portOwner : PPort → PCanon
  | .sizing => .pitting
  | .strength => .srm
  | .loop => .pitting
  | .procedure => .norm
  | .ledger => .ledger
  | .geometry => .tree
  | .environment => .env
  | .interval => .norm
  | .tailWeights => .env

/-- T-PIT-OWNERS (К-А4): канону питтинга принадлежат только метод оценки и модель петли. -/
theorem T_PIT_OWNERS (p : PPort) :
    portOwner p = PCanon.pitting ↔ p = PPort.sizing ∨ p = PPort.loop := by
  cases p <;> decide

/-- Метки склеек картины питтинга. -/
inductive PSeam where
  | ports  -- последовательно: поставщики → питтинг (С1–С4)
  | cells  -- параллельно: ячейка решения и ячейки с открытыми находками (П1)
  | back   -- петля: решение → запись допуска, опровержение → история, цепочка типа (Л1)
  | supply -- склейки между поставщиками: их каноны (Г-А1)
  deriving DecidableEq, Repr

/-- Поставщики: дерево, затем рядом история, среда, SRM; рядом с ними нормы. -/
def pitSup : Arch PCanon PSeam :=
  Arch.par PSeam.supply
    (Arch.seq PSeam.supply (Arch.atom PCanon.tree)
      (Arch.par PSeam.supply (Arch.atom PCanon.ledger)
        (Arch.par PSeam.supply (Arch.atom PCanon.env) (Arch.atom PCanon.srm))))
    (Arch.atom PCanon.norm)

/-- Картина питтинга: поставщики → питтинг; рядом другие ячейки борта; петля через историю. -/
def pitArch : Arch PCanon PSeam :=
  Arch.loop PSeam.back
    (Arch.par PSeam.cells (Arch.seq PSeam.ports pitSup (Arch.atom PCanon.pitting))
      (Arch.atom PCanon.others))
    (Arch.atom PCanon.ledger)

section PitArch

variable {α : Type} [DecidableEq α]

/-- Склейка портов (последовательно, С1–С3): числа решения — выходы действующих узлов
привязки нужного вида в стопке ячейки, покрытых свидетельством своей роли. -/
structure PitSeq (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) :
    Prop where
  /-- Единый вердикт стопки: узлы поставщиков без разрыва (шайба по стопке). -/
  verdict : Verdict G c cell
  /-- С1: узел нужного вида, в графе и в стопке ячейки. -/
  bound : Bound G c cell b
  /-- С2: действующая версия. -/
  vers : versOK c b
  /-- С3: свидетельство своей роли. -/
  role : roleOK G c b
  /-- Порт дерева. -/
  geom : c.tree = some b.geometry
  /-- Порт метода оценки: глубина — выход метода в issue report. -/
  report : reportOK c cell b d
  /-- Порт истории борта. -/
  hist : histOK c cell b d
  /-- Порт среды (узел среды при весах узла ЦД борта). -/
  env : envOK c cell b d
  /-- Порт петли (выход узла петли; класс — в её области). -/
  loop : loopOK c cell b d
  /-- Порт SRM (остаточная долговечность при потере материала и наработке из истории). -/
  resid : residOK c cell b d
  /-- Порт нормы интервала. -/
  interval : intervalOK c cell b d
  /-- Выход нормы интервала не удлиняет интервал. -/
  shrink : ∀ k n, c.intervalRule b.interval k n ≤ n

/-- Склейка портов (последовательно, С4): число берётся только в области моделей. -/
structure PitDom (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) : Prop where
  ctype : typeOK c cell b d
  mat : matOK c cell b
  feature : featureOK c cell b
  domain : d.maxDays ≤ c.modelDays b.loop

/-- Параллель ячеек (П1): доминирующий питтинг разделим с открытыми находками борта. -/
structure PitPar (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) : Prop where
  sep : sepOK c cell b d

/-- Петля (Л1, Л2): опровержение по парку действует сразу; нет самопродления; связанная
петля «питтинг ↔ трещина» без сжимающего сертификата — место исключено. -/
structure PitLoop (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) :
    Prop where
  noncrit : c.critical cell = some false
  unrefuted : ¬ refutedAt c b.sizing cell ∧ ¬ refutedAt c b.loop cell
  renew : renewOK G c cell d

/-- Вывод внутри границы канона питтинга. -/
structure PitCore (d : DamageCase) : Prop where
  allow : d.outcome = Outcome.allow

/-- T-PIT-SPLIT (К-А2): 21 условие полного допуска раскладываются без остатка — склейка
портов, область, параллель ячеек, петля, вывод. -/
theorem T_PIT_SPLIT (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) :
    FullAdmit G c cell b d ↔ PitSeq G c cell b d ∧ PitDom c cell b d ∧ PitPar c cell b d ∧
      PitLoop G c cell b d ∧ PitCore d := by
  constructor
  · intro h
    exact ⟨⟨h.verdict, h.bound, h.vers, h.role, h.geom, h.report, h.hist, h.env, h.loop,
      h.resid, h.interval, h.shrink⟩, ⟨h.ctype, h.mat, h.feature, h.domain⟩, ⟨h.sep⟩,
      ⟨h.noncrit, h.unrefuted, h.renew⟩, ⟨h.allow⟩⟩
  · rintro ⟨s, m, p, l, k⟩
    exact { verdict := s.verdict, bound := s.bound, vers := s.vers, role := s.role,
            geom := s.geom, report := s.report, hist := s.hist, ctype := m.ctype,
            mat := m.mat, feature := m.feature, noncrit := l.noncrit, env := s.env,
            loop := s.loop, resid := s.resid, sep := p.sep, allow := k.allow,
            unrefuted := l.unrefuted, interval := s.interval, shrink := s.shrink,
            domain := m.domain, renew := l.renew }

/-- Сертификаты канонов картины. Каноны поставщиков в 0.3 не построены (Г-А1). -/
def pitCert (d : DamageCase) : PCanon → Prop
  | .tree => True
  | .ledger => True
  | .env => True
  | .srm => True
  | .norm => True
  | .pitting => PitCore d
  | .others => True

/-- Условия склеек картины по меткам. -/
def pitSeam (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) :
    PSeam → Prop
  | .ports => PitSeq G c cell b d ∧ PitDom c cell b d
  | .cells => PitPar c cell b d
  | .back => PitLoop G c cell b d
  | .supply => True

/-- Склейка картины питтинга. -/
def pitGlue (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) :
    Glue PCanon PSeam :=
  { cert := pitCert d, seam := pitSeam G c cell b d }

/-- T-PIT-ARCH (К-А2): полный допуск канона питтинга тогда и только тогда, когда держится его
картина в архитектуре. -/
theorem T_PIT_ARCH (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) :
    FullAdmit G c cell b d ↔ Arch.holds (pitGlue G c cell b d) pitArch := by
  rw [T_PIT_SPLIT]
  simp only [pitArch, pitSup, Arch.holds, pitGlue, pitCert, pitSeam]
  tauto

/-- T-PIT-REASON (К-А3): нет полного допуска — отказ называет шов картины. -/
theorem T_PIT_REASON (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ¬ FullAdmit G c cell b d) :
    ∃ x ∈ Arch.seams pitArch, ¬ Seam.holds (pitGlue G c cell b d) x :=
  T_ARCH_REASON _ _ fun ha => h ((T_PIT_ARCH G c cell b d).mpr ha)

/-- T-PIT-CORE-SAFE (К-А3): безопасность допуска следует из вывода внутри границы и
допущений Д1, Д2; склейки дают только то, что числа вывода — выходы поставщиков. -/
theorem T_PIT_CORE_SAFE (d : DamageCase) (k : PitCore d) (a : ℕ → ℚ) (h0 : 0 ≤ a 0)
    (hmeas : |a 0 - d.depth.value| ≤ d.depth.tol)
    (hstep : ∀ n, a (n + 1) ≤ d.loop.q * a n + d.loop.g) :
    (∀ n, a n ≤ d.depth.worst + d.loop.B) ∧ d.maxCycles ≤ d.resid :=
  T_ADMIT_SAFE d k.allow a h0 hmeas hstep

end PitArch

/-- TEST-PIT-ARCH-SEAMS: в картине питтинга 15 швов — 8 канонов и 7 склеек. -/
theorem TEST_pit_arch_seams : (Arch.seams pitArch).length = 15 := rfl

end Canon

#print axioms Canon.T_ARCH_WASHER
#print axioms Canon.T_ARCH_SEAM
#print axioms Canon.T_ARCH_INHERIT
#print axioms Canon.T_ARCH_REASON
#print axioms Canon.T_PIT_OWNERS
#print axioms Canon.T_PIT_SPLIT
#print axioms Canon.T_PIT_ARCH
#print axioms Canon.T_PIT_REASON
#print axioms Canon.T_PIT_CORE_SAFE
#print axioms Canon.TEST_pit_arch_seams
