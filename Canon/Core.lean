/-
Copyright (c) 2026 Andrey Bashun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrey Bashun
-/
import Mathlib

/-!
# Canon.Core v0.3.14 — единое ядро канона

v0.3.14: только текст Г8 (связанная петля «питтинг ↔ трещина» — 0.5) и описание
T-FULL-CRITICAL. Логика и теоремы не менялись.

v0.3.13: класс среды ячейки. Осмотр даёт состояние среды в момент контроля, а не класс:
класс ячейки выдаёт модель класса среды — цифровой CPCP мастер-ЦД (модель → данные
повреждений → модель). Узел модели класса среды входит в привязку (`Binding.environment`);
класс в записи действителен, только если выдан этим узлом (`classBy`), в том числе после
ремонта (`classFresh`). В 0.3 узел висит долгом sorry_fw (владелец — мастер-ЦД, 0.4):
полного допуска нет (T-FULL-ENVIRONMENT). Класс из осмотра не принимается
(T-FULL-CLASS-SOURCE). Классы долга сведены к B-8 (см. `DebtClass`).

v0.3.12: Г10 переписана. Пересмотр весов — новая версия модели, новым узлом: прежний допуск
по ячейке закрыт, ячейка решается заново по новой версии. Логика и теоремы не менялись.

v0.3.11: итоги пятого прогона.
* Случай 12: замер или оценка с источником после полёта, в пределах сертификата допуска,
  достоверно выше коридора решения (худшая оценка глубины плюс потолок роста петли), —
  ошибка модели или метода. Опровергаются оба узла решения — метод оценки и модель петли
  (блокировка ветки ЦД; решение переходит к ИТП, контекст И). Честный рост по петле ложной
  тревоги не даёт (T-FLIGHT-NO-FALSE-ALARM). Запись допуска несёт узлы метода и петли, класс
  микросреды, коридор решения и предел сертификата (`admitRecord`). Опровержение без полёта —
  как в v0.3.7, против оценки.
* Участок блокировки: опровержение действует не на весь метод, а на участок области модели —
  метод на «материал × конструктивные признаки» зоны, петля на «материал × класс микросреды»
  (`sliceM`, `sliceL`), на всём парке (T-REFUTED-TAIL). Зона другого материала допуск
  сохраняет (T-SLICE-NARROW). Участок неизвестен (материал зоны ошибки) — блокируется весь
  метод и вся петля (T-SLICE-UNKNOWN). Опровержение — условие полного допуска
  (`unrefuted`), а не разрыв узла: разрыв узла не знает участка; причин разрыва девять.
* Материал зоны — из октантного дерева; неизвестен — допуска нет (T-FULL-MATERIAL-UNKNOWN).
  Вид коррозии указывается в issue report и должен входить в область метода и петли; иначе
  — механизм без канона, допуска нет (T-FULL-TYPE).
* Случай 16: двойник — градусник. Сертификат — граница «не более N циклов и не позднее
  D дней»; как уложить её в программу ТО, решают эксплуатант и ИТП. Условие покрытия задачей
  программы (`coverOK`), программа ТО в контексте и узел программы в привязке удалены
  (T-COVER-INSPECTION, T-COVER-MONO, T-NO-NEW-TASKS, T-FULL-COVER сняты).
* Случаи 1, 7, 9: пересмотр модели без опровержения выданные допуски не отзывает (Г10).

v0.3.10: атаки на разделимость.
* Ремонт закрывает только находки не позже своей даты: новая находка в отремонтированной
  ячейке снова учитывается как соседний питтинг.
* Любая запись осмотра с ячейкой — находка (сущность на дереве, Д5), с оценкой глубины или
  без: находка без глубины проверку разделимости не обходит.
* Повторное поражение по виду прежнего ремонта: всегда флаг CPCP, но не автоматический
  отказ. После замены — обычная оценка; после ремонта по SRM — оценка с текущей толщиной:
  допустимая потеря уменьшена на снятый материал (`thickOK`). Предохранитель: класс
  микросреды установлен осмотром после последнего ремонта ячейки (`classFresh`).
  T-ESCALATED-NO-ADMIT снята (флаг больше не отказ); T-FLAG-IFF-REPEAT сохранена.

v0.3.9: кандидаты пятого прогона.
* Узел прочности — цифровое SRM: модель на базе двойника (октантное дерево), выведенная из
  прочностного расчёта. Её выходы: допустимая потеря материала по детали, правило
  разделимости питтингов (шаг по материалу, геометрия питтинга — внутри модели). Как модель
  она покрывается свидетельством — сверкой с прочностным расчётом и бумажным SRM.
* Разделимость: незакрытый доминирующий питтинг этого борта, не разделимый с ячейкой по
  правилу цифрового SRM, — нет допуска (T-FULL-SEP). Объединённое повреждение двойник не
  оценивает.
* Опровержение метода по парку действует сразу, без подписи (ошибка в безопасную сторону);
  подпись разработчика нужна для восстановления — новым узлом метода.

v0.3.8: находки четвёртого прогона.
* Области задач программы ТО — наборы ячеек октантного дерева (вид задачи — зонная или по
  конструкции — канону не нужен: задачи переходят друг в друга по правилам MSG-3). Строки
  зон удалены.
* Допустимая потеря материала случая равна допуску SRM для детали ячейки (деталь — по
  октантному дереву); деталь неизвестна или число не то — нет допуска (T-FULL-PART-UNKNOWN,
  T-FULL-ALLOW-MISMATCH).
* Ячейка критического сечения с ограниченным ресурсом — нет допуска: связанная петля
  «питтинг ↔ трещина» не сертифицирована одномерной петлёй (T-FULL-CRITICAL); случай уходит в
  контекст И (SRM направляет к разработчику).

v0.3.7: пункты 4 и 6 третьего прогона, тесты-атаки.
* Т2: замер после зачистки (контекст И), нижний край которого выше худшего края оценки двойника по
  той же ячейке того же борта при той же наработке, опровергает метод оценки. Issue report для
  допуска обязан указывать метод из привязки (иначе он неопровержим). Опровергнутый метод — разрыв
  (десятая причина `isGap`); запись в цепочке типа снимает все допуски по парку на этом методе
  (T-REFUTED-FLEET, T-FULL-REFUTED-FLEET). Честный метод честным замером не опровергается
  (T-REFUTE-NO-FALSE-ALARM). Восстановление — только новый узел метода.
* Конструктивный признак ячейки (кромка, шов, отверстие) из мастер-модели должен входить в
  область модели петли и модели прочности; неизвестный признак — нет допуска
  (T-FULL-FEATURE-UNKNOWN, T-FULL-FEATURE-OUT). Узел мастер-модели — в привязке.

v0.3.6: итоги третьего прогона, пункты 2, 3, 5.
* Сертификат двойника выводится только из моделей (область петли), без программы ТО.
  Осмотры только из программы: двойник не создаёт задач, допуск действует до планового
  осмотра зоны, который наступает не позже предела сертификата (`coverOK`,
  T-COVER-INSPECTION, T-NO-NEW-TASKS); новая или более короткая задача применимость не
  ломает (T-COVER-MONO). Удалены отдельные интервалы осмотров, план до ТО в данных случая,
  `DamageCase.wf`, T-REPAIR-STRICTER, T-OUT-OF-DOMAIN и узел нормы интервалов в привязке.
* Ремонт — передача ИТП: ремонт по SRM (контекст И); разрешения двойник не выдаёт.
* Память ячейки: неизвестная история — нет допуска (T-HIST-UNKNOWN); повторное поражение
  (находка в ячейке, где коррозия удалена ремонтом) — ремонт и флаг эскалации в CPCP
  (T-REPEAT-FLAG, T-FLAG-IFF-REPEAT, T-ESCALATED-NO-ADMIT). Записи истории не являются
  свидетельствами моделей (T-HISTORY-INERT).
* Нет самопродления: продление требует нового основания в стопке — нового анализа или нового
  физического свидетельства (T-NO-SELF-EXTEND); для двойника — только через разработчика
  (T-NO-SELF-RENEW). Записи выводятся: запись допуска порождается решением со стопкой
  решения (`admitRecord`), поэтому повторный допуск на том же графе невозможен
  (T-DERIVED-NO-RENEW).

## Область сертификата двойника (v0.3.14)

Сертификат — отложенный дефект конструкции (MEL только на конструкцию): «не более N циклов
и не позднее D дней — что раньше», N и D — область модели петли. Ниже — что он кроет и что
нет. В граф входит только то, на что сертификат опирается: допущения — узлами стопки ячейки
(статус `assumption` допустим только из регистра A), долги — разрывами. То, что за границей,
в стопку не входит: долг на стопке снял бы любой допуск.

Кроет (доказано при полном допуске `FullAdmit`):
* К1. Потеря материала не превышает допустимую (выход цифрового SRM для детали,
  коэффициент безопасности в нём) в пределах сертификата (T-FULL-SAFE) — при допущениях Д1
  и Д2 ниже. Что цифровое SRM не менее консервативно, чем прочностной расчёт по сетке
  опасных сечений и бумажное SRM, — условие вердикта: узел `Binding.strength` покрыт
  свидетельством сверки, иначе допуска нет. Новых моделей у двойника три: метод оценки
  глубины без зачистки, модель развития повреждения, цифровое SRM. Требований к коррозии,
  кроме влияния на прочность, нет.
* К2. Числа решения берутся из узлов стопки ячейки, стопка проходит единый вердикт:
  метод оценки покрыт свидетельствами, процедура одобрена, роли указаны (`Bound`, `Verdict`).
* К3. Глубина — из issue report этого борта по этой ячейке; класс микросреды выдан моделью
  класса среды (мастер-ЦД, узел `Binding.environment`) и входит в область модели петли
  (`reportOK`, `classOK`); класс из осмотра не принимается (T-FULL-CLASS-SOURCE).
* К4. Сертификат — граница, не план: «не более N циклов и не позднее D дней — что раньше»
  (`permit`). Задач двойник не создаёт и программу ТО не проверяет: как уложить срок в
  программу, решают эксплуатант и ИТП (двойник — градусник).
* К5. История ячейки известна; повторное поражение — всегда флаг в CPCP (T-HIST-UNKNOWN,
  T-FLAG-IFF-REPEAT); допуск — только с текущей толщиной (снятый ремонтами по SRM материал
  вычтен, после замены — заново) и классом микросреды, пересчитанным моделью класса среды
  после ремонта (T-FULL-THICK, T-FULL-CLASS-STALE).
* К6. Самопродления нет: повторный допуск на той же стопке невозможен, нужен новый анализ
  разработчика (T-DERIVED-NO-RENEW, T-NO-SELF-RENEW, T-NO-SELF-EXTEND).
* К7. Иначе — ремонт по SRM: двойник не хуже сегодняшней процедуры (T-DEFAULT-REPAIR).
* К8. Метод оценки, опровергнутый замером после зачистки без полёта (против оценки), допуска
  не даёт на своём участке ни на одном борту парка (T-FULL-REFUTED-FLEET). Замер или оценка
  после полёта в пределах сертификата, достоверно выше коридора решения, опровергает и
  метод, и модель петли решения на их участках по парку (T-FLIGHT-REFUTE-METHOD,
  T-FLIGHT-REFUTE-LOOP, T-FULL-REFUTED-LOOP-FLEET): ветка ЦД блокируется, решение — у ИТП
  (контекст И). Участок — материал × признаки (метод), материал × класс среды (петля);
  неизвестный участок — блокировка всего метода (T-SLICE-UNKNOWN, T-SLICE-NARROW). Честный
  метод честным замером не опровергается, честный рост по петле — тоже
  (T-REFUTE-NO-FALSE-ALARM, T-FLIGHT-NO-FALSE-ALARM). Опровержение действует сразу, без
  подписи: ложное схлопывание безопасно, задержка — нет. Восстановление — только новым узлом
  (новый анализ разработчика).
* К9. Конструктивные признаки ячейки входят в область модели петли и модели прочности
  (`featureOK`); неизвестный признак — допуска нет.
* К10. Допустимая потеря материала — выход цифрового SRM именно для детали ячейки
  (`allowOK`).
* К11. Ячейки критического сечения с ограниченным ресурсом двойник не допускает
  (T-FULL-CRITICAL); признак ячейки неизвестен — тоже нет допуска.
* К12. Доминирующий питтинг ячейки разделим со всеми незакрытыми доминирующими питтингами
  борта по правилу цифрового SRM (`sepOK`, T-FULL-SEP).
* К13. Материал зоны известен (октантное дерево); вид коррозии из issue report входит в
  область метода и петли (T-FULL-MATERIAL-UNKNOWN, T-FULL-TYPE).

Допущения (сертификат на них опирается; в графе — узлы стопки, в T-FULL-SAFE — гипотезы):
* Д1. Реальное развитие повреждения подчинено модели петли — гипотеза `hstep`;
  узел `Binding.loop`. Шаг петли — блок «циклов или дней, что раньше»: рост за шаг покрывает
  и налёт, и время на стоянке. Канон проверяет покрытие и область модели, но не физику.
* Д2. Истинная начальная глубина — в пределах погрешности метода оценки — гипотеза
  `hmeas`; узел `Binding.sizing`. Это качество валидации метода.
* Д3. Цепочка записей истории борта полна: записи есть только как результат решений;
  узел `Binding.ledger`. Повреждение, введённое ИТП на октантном дереве, — постоянная
  сущность: записи не удаляются, после ремонта добавляется запись ремонта. Опровержение
  метода попадает в цепочку типа (общую для парка).
* Д4. Октантное дерево (индекс из мастер-модели) верно задаёт привязку ячейки к детали, к
  материалу, к конструктивным признакам и к критическим сечениям; узел `Binding.geometry`.
* Д5. Ввод ИТП: повреждение введено измельчением дерева до покрытия всех питтингов или до
  доминирующих питтингов; доминирующий питтинг — самый глубокий в своей группе. Запись
  осмотра с ячейкой — всегда находка; чистый осмотр записывается по области осмотра, без
  ячейки.
* Д6. Снято в v0.3.11 (прогноз программы ТО в сертификат не входит).
* Д7. Программа ТО держит механизм; по флоту нет данных о более частых находках по ячейке
  (в 0.4 — условие интерфейса с мастер-ЦД флота, цифровым CPCP).

Граница (сертификат этого не утверждает):
* Г1. Расчёт чисел внутри узлов (допуски SRM, q, g, B) — вне ядра.
* Г2. Зона подозрения: замер выше худшей оценки, но в пределах собственной погрешности
  замера, метод не опровергает (опровержение — только достоверное).
* Г3. Замер после полёта не разделяет ошибку метода и ошибку петли: опровергаются оба узла.
  Замер после истечения сертификата (рост вне области модели) и замер в коридоре решения не
  опровергают. Без записи допуска (нет коридора) замер после полёта опровергает только
  решение своего случая (T-CONTROL-REFUTE).
* Г4. Программа ТО и её изменения (новые задачи, сдвиг интервалов) — вне сертификата.
* Г5. Несколько повреждений в одной ячейке, другие механизмы, случайные повреждения:
  сертификат — на одно повреждение одной ячейки.
* Г6. Повторение по ячейке на разных бортах и мероприятия по флоту — флаг в CPCP, 0.4.
* Г7. Реальные данные: числа и правила тестов — тестовые; пока одобрение процедуры или
  модель класса среды (мастер-ЦД, 0.4) висят долгом, полного допуска нет
  (T-FULL-PROCEDURE, T-FULL-ENVIRONMENT).
* Г8. Связанная петля «питтинг ↔ трещина» (критические сечения с ограниченным ресурсом) —
  в 0.5, после переноса многомерного сертификата петли (проверка — SoundSlices). Связь в
  одну сторону (последовательная композиция 0.4) такие ячейки не открывает. До 0.5 такие
  ячейки исключены (К11).
* Г9. Порядок находки и ремонта — по дате в днях: находка и ремонт в один день считаются
  закрытием.
* Г10. Пересмотр весов модели — не опровержение, а новая версия модели. Версия вводится новым
  узлом модели с подписью разработчика; с этого момента прежний допуск по ячейке закрыт, и
  ячейка сразу решается заново по новой версии: новая граница (длиннее или короче) или
  ремонт. Другие участки и борта не блокируются. Новый узел — новое основание, повторный
  допуск проходит (`renewOK`, TEST-FULL-RENEWED); обновление весов без нового узла нового
  допуска не даёт (T-NO-SELF-RENEW, T-DERIVED-NO-RENEW). Статус действующего допуска канон
  не ведёт: новое решение по ячейке заменяет прежнее. Перерешение всех бортов с действующими
  допусками на этой модели — вне канона (мастер-ЦД флота, 0.4).
* Г11. Качество двойника (отданный зря запас, калибровка, польза против бумажного контура) и
  ввод метода в строй (теневой режим) — вне сертификата: сертификат кроет только
  безопасность. Петля здоровья — 0.4.
* Г12. Блокировка ветки ЦД передаёт решение ИТП (контекст И, бумажный контур); режим
  деградации и его организация — вне канона.
* Г13. Опровержение действует на участке; обобщение нескольких опровержений на соседних
  участках (например, на одном материале при разных классах среды) — вне сертификата,
  мастер-ЦД и петля здоровья, 0.4. Вид коррозии в 0.3 один (питтинг): как ключ участка не
  используется.

v0.3.5: второй оборот прогона — глубина из issue report, класс микросреды против
области модели, интервалы осмотров из нормы, контрольные осмотры как опровержение.

v0.3.4: второй оборот по прогону питтинга — два исхода (допуск с ограничением / ремонт),
свидетельство с бортом и источником, роли, привязка чисел решения к узлам графа.

v0.3.3: ядро эксплуатации — локальное коррозионное повреждение (B-14).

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
Класс `assumption` убран по G1: принятое допущение — запись регистра A, а не долг.

Соответствие базе B-8 (v0.3.13): `futureWork`, `empirical`, `procedural` — подвиды sorry_fw
(закрываются доказательством, данными, процедурой); `rule` — sorry_rul; sorry_obs(Δ) — в 0.4
вместе с Δ. Долг доказательства в Lean — именованная аксиома (реестр — `#print axioms`,
гейт в режиме work); долг узла графа вне Lean — запись реестра; мост — запись реестра на
узле работы для каждой её именованной аксиомы. -/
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
  | inspection -- осмотр борта (issue report)
  | repair     -- запись ремонта ячейки борта: коррозия удалена (память ячейки)
  | dtAdmit    -- запись допуска двойника по ячейке борта; `stack` — стопка решения
  | baseline   -- исходное состояние ячейки борта: с этой записи история ячейки известна
  | cleaned    -- замер после зачистки (контекст И): физическая глубина с погрешностью замера
  deriving DecidableEq, Repr

/-- Запись наблюдает модель (может её покрывать). Записи истории ячейки (ремонт, допуск,
исходное состояние) — не свидетельства моделей: иначе решение двойника подтверждало бы
собственные модели. -/
def EvKind.observes : EvKind → Bool
  | .static => true
  | .fatigue => true
  | .leaders => true
  | .inspection => true
  | .repair => false
  | .dtAdmit => false
  | .baseline => false
  | .cleaned => true

/-- Запись — новое физическое основание для продления: испытания и наработка лидеров.
Осмотр борта без зачистки — новые данные для той же модели, а не основание (пункт 5). -/
def EvKind.grounds : EvKind → Bool
  | .static => true
  | .fatigue => true
  | .leaders => true
  | .inspection => false
  | .repair => false
  | .dtAdmit => false
  | .baseline => false
  | .cleaned => true

/-- Измерение (оценка) с погрешностью: худший край — значение плюс допуск. -/
structure Meas where
  value : ℚ
  tol : ℚ
  deriving DecidableEq

/-- Худший край измерения. -/
def Meas.worst (m : Meas) : ℚ := m.value + m.tol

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
  /-- Борт (для свидетельств экземпляра). -/
  tail : String := ""
  /-- Дата записи (номер дня). -/
  date : ℕ := 0
  /-- Наработка борта на дату записи (циклы). -/
  usage : ℕ := 0
  /-- Источник: номер отчёта, протокола, карты осмотра. Пусто — запись не покрывает. -/
  source : String := ""
  /-- Ячейка, к которой относится запись осмотра. -/
  cell : Option α := none
  /-- Оценка глубины повреждения в записи осмотра. -/
  depth : Option Meas := none
  /-- Класс микросреды ячейки в записи. Действителен для допуска, только если выдан моделью
  класса среды (`classBy`): осмотр даёт состояние среды в момент контроля, а не класс. -/
  envClass : Option ℕ := none
  /-- Узел-модель, выдавший класс среды в записи (модель класса среды мастер-ЦД). -/
  classBy : Option α := none
  /-- Вид коррозии, установленный осмотром (код из нормы). `none` — не указан. -/
  ctype : Option ℕ := none
  /-- Стопка решения (для записи допуска): узлы, на которых допуск был выдан. -/
  stack : Finset α := ∅
  /-- Метод оценки (узел-модель), которым получена глубина в записи осмотра. -/
  method : Option α := none
  /-- Запись ремонта: замена детали (материал новый). -/
  replaced : Bool := false
  /-- Запись ремонта: суммарно снятый материал в ячейке после этого ремонта (с последней
  замены; для замены — 0). -/
  removed : ℚ := 0
  /-- Запись допуска: узел модели петли решения. -/
  loopNode : Option α := none
  /-- Запись допуска: коридор решения — худшая оценка глубины плюс потолок роста петли. -/
  ceiling : Option ℚ := none
  /-- Запись допуска: предел сертификата (циклы, дни) от наработки и даты решения. -/
  permCycles : ℕ := 0
  permDays : ℕ := 0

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
  /-- Записи истории ячейки не меняют ресурс моделей. -/
  records : ∀ m evs (e : Evidence α), e.kind.observes = false → r.f m (e :: evs) = r.f m evs

/-- T-REFUTE-ANYWHERE: замечание в любом месте набора ограничивает ресурс сверху. -/
theorem T_REFUTE_ANYWHERE {α : Type} (r : Rule α) (hr : RuleOK r) {m : α}
    {evs : List (Evidence α)} {e : Evidence α} {y : ℕ}
    (he : e ∈ evs) (hm : m ∈ e.covers) (hy : e.finding = some y) :
    r.f m evs ≤ r.bound e y := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  exact le_trans (le_of_eq (hr.perm m _ _ List.perm_middle))
    (hr.capFinding m (s ++ t) e y hm hy)

/-- Роль подписанта процедурного узла. -/
inductive Role where
  | none      -- роль не указана
  | engineer  -- инженер ТО (первичная оценка)
  | developer -- разработчик (прочностной анализ, карта ремонта)
  | regulator -- регулятор (одобрение процедуры)
  deriving DecidableEq, Repr

/-- Контекст графа: виды узлов, статусы, роли, реестры, правило, свидетельства. -/
structure Ctx (α : Type) where
  kind : α → NodeKind
  st : α → Status
  ledger : List (Debt α)
  /-- Регистр допущений A: статус `assumption` допустим только для узлов из него. -/
  areg : Finset α
  /-- Ссылка: документ нормы или источник свидетельства. -/
  ref : α → String
  /-- Роль подписанта: обязательна для процедурных узлов. -/
  role : α → Role
  rule : Rule α
  evs : List (Evidence α)
  /-- Классы микросреды, для которых действительна модель (область применимости). -/
  modelClasses : α → Finset ℕ := fun _ => ∅
  /-- Деталь ячейки по октантному дереву. `none` — неизвестна. -/
  partOf : α → Option String := fun _ => none
  /-- Цифровое SRM: допустимая потеря материала детали (коэффициент безопасности в нём). -/
  allowable : String → Option ℚ := fun _ => none
  /-- Цифровое SRM: доминирующие питтинги в двух ячейках разделимы (шаг по материалу и
  геометрия питтинга — внутри модели). По умолчанию — не разделимы. -/
  separate : α → α → Bool := fun _ _ => false
  /-- Ячейка в критическом сечении с ограниченным ресурсом (по октантному дереву из
  прочностного расчёта). `none` — неизвестно. -/
  critical : α → Option Bool := fun _ => none
  /-- Конструктивные признаки ячейки из мастер-модели (коды классов). `none` — неизвестны. -/
  featuresOf : α → Option (Finset ℕ) := fun _ => none
  /-- Конструктивные признаки, для которых действительна модель (область применимости). -/
  modelFeatures : α → Finset ℕ := fun _ => ∅
  /-- Материал зоны ячейки по октантному дереву. `none` — неизвестен. -/
  materialOf : α → Option String := fun _ => none
  /-- Виды коррозии, для которых действительна модель (область применимости). -/
  modelTypes : α → Finset ℕ := fun _ => ∅

section Verdict

variable {α : Type} [DecidableEq α]

/-- Модель m покрыта: есть наблюдающая запись с источником, чей узел — свидетельство
с ребром в m. -/
abbrev covered (G : Graph α) (c : Ctx α) (m : α) : Prop :=
  ∃ e ∈ c.evs, m ∈ e.covers ∧ m ∈ G.adj e.node ∧ c.kind e.node = NodeKind.evidence ∧
    e.source ≠ "" ∧ e.kind.observes = true

instance (G : Graph α) (c : Ctx α) (m : α) : Decidable (covered G c m) := by
  unfold covered; infer_instance

/-- Замер `meas` достоверно выше оценки `est`: нижний край замера выше худшего края оценки. -/
def refutes : Option Meas → Option Meas → Prop
  | some est, some meas => est.worst < meas.value - meas.tol
  | _, _ => False

instance (est meas : Option Meas) : Decidable (refutes est meas) := by
  unfold refutes; split <;> infer_instance

/-- Замер `meas` достоверно выше коридора решения `ceil`: нижний край замера выше
худшей оценки глубины плюс потолок роста. -/
def exceeds : Option ℚ → Option Meas → Prop
  | some ceil, some meas => ceil < meas.value - meas.tol
  | _, _ => False

instance (ceil : Option ℚ) (meas : Option Meas) : Decidable (exceeds ceil meas) := by
  unfold exceeds; split <;> infer_instance

/-- Участок метода оценки (v0.3.11): ошибка в зоне x блокирует метод в зоне y того же материала
с теми же конструктивными признаками. Участок x неизвестен — блокируется весь метод. -/
def sliceM (c : Ctx α) (x y : α) : Prop :=
  match c.materialOf x, c.featuresOf x with
  | some p, some S => c.materialOf y = some p ∧ c.featuresOf y = some S
  | _, _ => True

instance (c : Ctx α) (x y : α) : Decidable (sliceM c x y) := by
  unfold sliceM; split <;> infer_instance

/-- Участок модели петли: тот же материал и тот же класс микросреды `k` (класс решения из
записи допуска). Материал зоны x или класс решения неизвестен — блокируется вся модель. -/
def sliceL (c : Ctx α) (k : Option ℕ) (x y : α) : Prop :=
  match c.materialOf x, k with
  | some p, some k => c.materialOf y = some p ∧ ∃ f ∈ c.evs, f.cell = some y ∧ f.envClass = some k
  | _, _ => True

instance (c : Ctx α) (k : Option ℕ) (x y : α) : Decidable (sliceL c k x y) := by
  unfold sliceL; split <;> infer_instance

/-- Участок метода по ячейке записи; запись без ячейки не сужает (fail-safe). -/
def onCellM (c : Ctx α) (o : Option α) (y : α) : Prop :=
  match o with
  | some x => sliceM c x y
  | none => True

instance (c : Ctx α) (o : Option α) (y : α) : Decidable (onCellM c o y) := by
  unfold onCellM; split <;> infer_instance

/-- Участок петли по ячейке записи; запись без ячейки не сужает (fail-safe). -/
def onCellL (c : Ctx α) (k : Option ℕ) (o : Option α) (y : α) : Prop :=
  match o with
  | some x => sliceL c k x y
  | none => True

instance (c : Ctx α) (k : Option ℕ) (o : Option α) (y : α) : Decidable (onCellL c k o y) := by
  unfold onCellL; split <;> infer_instance

/-- Без полёта: замер после зачистки (контекст И) с источником и оценка методом s по той же
ячейке того же борта при той же наработке; замер достоверно выше оценки. Действует на
участке метода зоны замера. -/
abbrev refutedStill (c : Ctx α) (s y : α) : Prop :=
  ∃ m ∈ c.evs, ∃ e ∈ c.evs, m.kind = EvKind.cleaned ∧ m.source ≠ "" ∧
    e.kind = EvKind.inspection ∧ e.method = some s ∧ e.tail = m.tail ∧ e.cell = m.cell ∧
    e.usage = m.usage ∧ onCellM c m.cell y ∧ refutes e.depth m.depth

/-- После полёта (случай 12): замер или оценка с источником по ячейке, где действует допуск,
в пределах сертификата этого допуска, достоверно выше коридора решения. Метод решения
опровергнут на участке метода зоны допуска. -/
abbrev refutedFlightM (c : Ctx α) (s y : α) : Prop :=
  ∃ m ∈ c.evs, ∃ a ∈ c.evs, (m.kind = EvKind.cleaned ∨ m.kind = EvKind.inspection) ∧
    m.source ≠ "" ∧ a.kind = EvKind.dtAdmit ∧ a.method = some s ∧
    a.tail = m.tail ∧ a.cell = m.cell ∧ a.usage ≤ m.usage ∧
    m.usage ≤ a.usage + a.permCycles ∧ m.date ≤ a.date + a.permDays ∧
    onCellM c a.cell y ∧ exceeds a.ceiling m.depth

/-- То же для модели петли решения — на участке петли зоны допуска. Ошибка метода и петли не
разделяется: опровергаются оба (блокировка ветки ЦД на участке). -/
abbrev refutedFlightL (c : Ctx α) (s y : α) : Prop :=
  ∃ m ∈ c.evs, ∃ a ∈ c.evs, (m.kind = EvKind.cleaned ∨ m.kind = EvKind.inspection) ∧
    m.source ≠ "" ∧ a.kind = EvKind.dtAdmit ∧ a.loopNode = some s ∧
    a.tail = m.tail ∧ a.cell = m.cell ∧ a.usage ≤ m.usage ∧
    m.usage ≤ a.usage + a.permCycles ∧ m.date ≤ a.date + a.permDays ∧
    onCellL c a.envClass a.cell y ∧ exceeds a.ceiling m.depth

/-- Модель s опровергнута для зоны y: без полёта — против оценки, после полёта — против
коридора решения; на участке, а не по всему методу. -/
abbrev refutedAt (c : Ctx α) (s y : α) : Prop :=
  refutedStill c s y ∨ refutedFlightM c s y ∨ refutedFlightL c s y

instance (c : Ctx α) (s y : α) : Decidable (refutedAt c s y) := by
  unfold refutedAt refutedStill refutedFlightM refutedFlightL; infer_instance

/-- Разрыв: узел не выведен по одной из девяти причин (v0.3.11: опровержение действует на
участке и проверяется в полном допуске, а не как разрыв узла). -/
abbrev isGap (G : Graph α) (c : Ctx α) (s : α) : Prop :=
  c.st s = Status.open ∨
  (∃ d ∈ c.ledger, d.origin = some s) ∨
  (c.st s = Status.assumption ∧ s ∉ c.areg) ∨
  ((c.kind s = NodeKind.norm ∨ c.kind s = NodeKind.evidence) ∧ c.ref s = "") ∨
  (c.kind s = NodeKind.composite ∧ preds G s = ∅) ∨
  (c.kind s = NodeKind.model ∧ ¬ covered G c s) ∨
  (c.kind s = NodeKind.model ∧ c.rule.source = "") ∨
  (∃ w ∈ G.adj s, w ∈ basisC G s) ∨
  (c.st s = Status.procedural ∧ c.role s = Role.none)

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
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw, hb⟩)))))))) hr

/-- T-V-NOROLE: процедурный узел без роли подписанта — разрыв. -/
theorem T_V_NOROLE (G : Graph α) (c : Ctx α) {s r : α}
    (hn : s ∈ G.nodes) (h : c.st s = Status.procedural) (hr0 : c.role s = Role.none)
    (hr : Reach G s r) : ¬ Verdict G c r :=
  T_V_GAP G c hn
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hr0⟩)))))))) hr

/-- T-REFUTE-NO-FALSE-ALARM: если истинная глубина лежит в пределах погрешности оценки
и замер честен, замер оценку не опровергает. -/
theorem T_REFUTE_NO_FALSE_ALARM (est meas : Meas) (x : ℚ) (hx : |x - est.value| ≤ est.tol)
    (hm : |x - meas.value| ≤ meas.tol) : ¬ refutes (some est) (some meas) := by
  intro h
  change est.value + est.tol < meas.value - meas.tol at h
  have h1 := (abs_le.mp hx).2
  have h2 := (abs_le.mp hm).1
  linarith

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

/-- T-HISTORY-INERT: запись истории ячейки (ремонт, допуск, исходное состояние) ресурс
изделия не меняет. -/
theorem T_HISTORY_INERT (G : Graph α) (kind : α → NodeKind) (r : Rule α) (hr : RuleOK r)
    (evs : List (Evidence α)) (e : Evidence α) (x : α) (he : e.kind.observes = false) :
    envOf G kind (fun m => r.f m (e :: evs)) x = envOf G kind (fun m => r.f m evs) x :=
  le_antisymm
    (T_ENV_MONO G kind _ _ x (fun m _ => le_of_eq (hr.records m evs e he)))
    (T_ENV_MONO G kind _ _ x (fun m _ => le_of_eq (hr.records m evs e he).symm))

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

/-! ### v0.3.6. Нет самопродления (пункт 5): любой сертификат

Продление требует в стопке нового основания: нового анализа (узел-модель, которого не было
в стопке) или нового физического свидетельства (запись с новым источником, вид которой —
основание, покрывающая модель стопки). Та же модель на новых данных — не основание.
Наработка лидеров — новое свидетельство и продлевает ресурс. -/

/-- Новое основание в стопке r при переходе (G, c) → (G', c'). Новизна записи — по источнику
(номеру документа): запись с источником, уже бывшим в наборе, не нова. Запись должна идти
от узла-свидетельства с ребром в покрываемую модель стопки (как в `covered`). -/
abbrev newGround (G : Graph α) (c : Ctx α) (G' : Graph α) (c' : Ctx α) (r : α) : Prop :=
  (∃ s ∈ basisC G' r, s ∉ basisC G r ∧ c'.kind s = NodeKind.model) ∨
  (∃ e ∈ c'.evs, (∀ e₀ ∈ c.evs, e₀.source ≠ e.source) ∧ e.kind.grounds = true ∧
    e.source ≠ "" ∧ c'.kind e.node = NodeKind.evidence ∧
    ∃ m ∈ modelsIn G' c'.kind r, m ∈ e.covers ∧ m ∈ G'.adj e.node)

instance (G : Graph α) (c : Ctx α) (G' : Graph α) (c' : Ctx α) (r : α) :
    Decidable (newGround G c G' c' r) := by
  unfold newGround; infer_instance

/-- Корректное продление ресурсного сертификата L → L': новая стопка проходит единый
вердикт (новый анализ сам должен быть выведен), новый сертификат корректен, и если
отработанный ресурс вырос — в стопке есть новое основание. -/
abbrev ExtOK (G : Graph α) (c : Ctx α) (L : LifeCert) (G' : Graph α) (c' : Ctx α)
    (L' : LifeCert) (r : α) : Prop :=
  Verdict G' c' r ∧ lifeOK G' c' r L' ∧ (L.proven < L'.proven → newGround G c G' c' r)

/-- T-NO-SELF-EXTEND: на том же графе, если ни одна новая запись не является основанием,
продления нет — как бы ни легли числа. -/
theorem T_NO_SELF_EXTEND (G : Graph α) (c c' : Ctx α) (r : α) (L L' : LifeCert)
    (hnew : ∀ e ∈ c'.evs, (∀ e₀ ∈ c.evs, e₀.source ≠ e.source) → e.kind.grounds = false)
    (hlt : L.proven < L'.proven) : ¬ ExtOK G c L G c' L' r := by
  rintro ⟨-, -, hg⟩
  rcases hg hlt with ⟨s, hs, hns, -⟩ | ⟨e, he, hfresh, hgr, -⟩
  · exact hns hs
  · rw [hnew e he hfresh] at hgr
    exact absurd hgr (by decide)

end Verdict

/-! ## v0.3.3. Ядро эксплуатации: локальное коррозионное повреждение (B-14)

Двойник решает для одного повреждения одного борта: допуск до планового ТО,
ремонт или недопуск. Числа повреждения — рациональные (мм), наработка — циклы и дни. -/

/-- T-MEAS-WORST: любое истинное значение в пределах допуска не выше худшего края. -/
theorem T_MEAS_WORST (m : Meas) (x : ℚ) (hx : |x - m.value| ≤ m.tol) : x ≤ m.worst := by
  unfold Meas.worst
  have h := (abs_le.mp hx).2
  linarith

/-- Сертификат петли «питтинг → трещина → рост»: за шаг размер a' ≤ q·a + g.
Свидетель затухания B: q·B + g ≤ B — потолок прироста на всё время. -/
structure LoopCert where
  q : ℚ
  g : ℚ
  B : ℚ

/-- Петля затухает и свидетель корректен. -/
def LoopCert.ok (L : LoopCert) : Prop :=
  0 ≤ L.q ∧ L.q < 1 ∧ 0 ≤ L.g ∧ 0 ≤ L.B ∧ L.q * L.B + L.g ≤ L.B

instance (L : LoopCert) : Decidable L.ok := by
  unfold LoopCert.ok; infer_instance

/-- T-LOOP-BOUND: при затухающей петле размер повреждения никогда не превышает
начальный плюс потолок прироста B. -/
theorem T_LOOP_BOUND (L : LoopCert) (hL : L.ok) (a : ℕ → ℚ) (h0 : 0 ≤ a 0)
    (hstep : ∀ n, a (n + 1) ≤ L.q * a n + L.g) : ∀ n, a n ≤ a 0 + L.B := by
  obtain ⟨hq0, hq1, _, hB0, hB⟩ := hL
  intro n
  induction n with
  | zero => linarith
  | succ n ih =>
    have h1 := hstep n
    have h2 : L.q * a n ≤ L.q * a 0 + L.q * L.B := by nlinarith
    have h3 : L.q * a 0 ≤ a 0 := by nlinarith
    linarith

/-- T-LOOP-GROWING: если петля не затухает (q ≥ 1) и приращение положительно,
свидетеля затухания не существует — допуска нет. -/
theorem T_LOOP_GROWING (q g B : ℚ) (hq : 1 ≤ q) (hg : 0 < g) (hB : 0 ≤ B) :
    ¬ (q * B + g ≤ B) := by
  intro h
  nlinarith

/-- Исход решения двойника. Сегодня у любой коррозии один исход — ремонт;
двойник расширяет его допуском с ограничением, когда может его сертифицировать. -/
inductive Outcome where
  | allow  -- допуск с ограничением до задачи программы по ячейке (не позже предела)
  | repair -- передача ИТП: ремонт по SRM (контекст И: после зачистки, типовой ремонт
           -- или запрос разработчику); двойник разрешения не выдаёт
  deriving DecidableEq, Repr

/-- Данные решения по одному повреждению одного борта. Числа берутся из узлов графа
(см. `Binding`): глубина — из проверенного метода оценки, `aCrit` — из остаточной
прочности, петля — из модели класса микросреды ячейки. -/
structure DamageCase where
  /-- Борт. -/
  tail : String
  /-- Номер issue report, из которого взята оценка глубины. -/
  report : String
  /-- Оценённая глубина повреждения с погрешностью метода оценки. -/
  depth : Meas
  /-- Сертификат петли (модель процесса — развития повреждения) для класса микросреды. -/
  loop : LoopCert
  /-- Допустимая потеря материала (глубина) для детали ячейки: допуск SRM из прочностного
  расчёта по сетке опасных сечений, коэффициент безопасности в нём (сверяется в `allowOK`).
  Имя поля историческое: это не размер разрушения. -/
  aCrit : ℚ
  /-- Область применимости модели петли: циклы и дни. Это и есть предел сертификата
  двойника; программа ТО в него не входит. -/
  maxCycles : ℕ
  maxDays : ℕ
  /-- Материал, уже снятый в ячейке ремонтами по SRM (текущая толщина); `aCrit` — остаток
  допустимой потери с его учётом. -/
  removed : ℚ := 0

/-- Условия допуска с ограничением. -/
def DamageCase.admitOK (d : DamageCase) : Prop :=
  d.loop.ok ∧ d.depth.worst + d.loop.B ≤ d.aCrit

instance (d : DamageCase) : Decidable d.admitOK := by
  unfold DamageCase.admitOK; infer_instance

/-- Решение: допуск с ограничением, если он сертифицирован; иначе ремонт. -/
def DamageCase.outcome (d : DamageCase) : Outcome :=
  if d.admitOK then Outcome.allow else Outcome.repair

/-- Сертификат двойника: «не более N циклов и не позднее D дней — что раньше». Выводится
из области модели петли, без программы ТО; осмотров разрешение не содержит. -/
structure Permit where
  cycles : ℕ
  days : ℕ

/-- Разрешение есть только при допуске; при ремонте разрешения нет. -/
def DamageCase.permit (d : DamageCase) : Option Permit :=
  if d.outcome = Outcome.allow then some ⟨d.maxCycles, d.maxDays⟩ else none

theorem T_OUTCOME_ADMIT (d : DamageCase) : d.outcome = Outcome.allow ↔ d.admitOK := by
  unfold DamageCase.outcome
  by_cases h1 : d.admitOK
  · simp [h1]
  · simp [h1]

/-- T-DEFAULT-REPAIR: без сертификата допуска — ремонт. Двойник не хуже сегодняшней
процедуры. -/
theorem T_DEFAULT_REPAIR (d : DamageCase) (h : ¬ d.admitOK) : d.outcome = Outcome.repair := by
  unfold DamageCase.outcome
  simp [h]

theorem permit_of_allow (d : DamageCase) (hd : d.outcome = Outcome.allow) :
    d.permit = some ⟨d.maxCycles, d.maxDays⟩ := by
  simp [DamageCase.permit, hd]

theorem permit_of_repair (d : DamageCase) (hd : d.outcome = Outcome.repair) :
    d.permit = none := by
  simp [DamageCase.permit, hd]

/-- T-ADMIT-SAFE: при допуске истинный размер повреждения (в пределах погрешности
оценки, по любой траектории, подчинённой петле) никогда не достигает критического. -/
theorem T_ADMIT_SAFE (d : DamageCase) (hd : d.outcome = Outcome.allow) (a : ℕ → ℚ)
    (h0 : 0 ≤ a 0) (hmeas : |a 0 - d.depth.value| ≤ d.depth.tol)
    (hstep : ∀ n, a (n + 1) ≤ d.loop.q * a n + d.loop.g) : ∀ n, a n ≤ d.aCrit := by
  obtain ⟨hL, hcrit⟩ := (T_OUTCOME_ADMIT d).mp hd
  intro n
  have hb := T_LOOP_BOUND d.loop hL a h0 hstep n
  have hw := T_MEAS_WORST d.depth (a 0) hmeas
  linarith

/-- T-NO-WITNESS: без свидетеля затухания — ремонт. -/
theorem T_NO_WITNESS (d : DamageCase) (h : ¬ d.loop.ok) : d.outcome = Outcome.repair := by
  apply T_DEFAULT_REPAIR
  rintro ⟨h1, -⟩
  exact h h1

/-- T-PERMIT-ADMIT: при допуске сертификат есть и лежит в области модели. -/
theorem T_PERMIT_ADMIT (d : DamageCase) (hd : d.outcome = Outcome.allow) :
    ∃ p, d.permit = some p ∧ p.cycles ≤ d.maxCycles ∧ p.days ≤ d.maxDays :=
  ⟨⟨d.maxCycles, d.maxDays⟩, permit_of_allow d hd, le_rfl, le_rfl⟩

/-! ### Экземпляр борта: контекст типа плюс данные борта -/

/-- Контекст борта: свидетельства и долги типа дополняются данными борта. -/
def tailCtx {α : Type} (c : Ctx α) (evs : List (Evidence α)) (ledger : List (Debt α)) :
    Ctx α :=
  { c with evs := c.evs ++ evs, ledger := c.ledger ++ ledger }

/-- T-TAIL-DEBT: долг типа не теряется в экземпляре борта. -/
theorem T_TAIL_DEBT {α : Type} (c : Ctx α) (evs : List (Evidence α))
    (ledger : List (Debt α)) {d : Debt α} (hd : d ∈ c.ledger) :
    d ∈ (tailCtx c evs ledger).ledger :=
  List.mem_append_left _ hd

/-- T-TAIL-COVER: покрытие модели свидетельствами типа сохраняется в экземпляре борта. -/
theorem T_TAIL_COVER {α : Type} (G : Graph α) (c : Ctx α)
    (evs : List (Evidence α)) (ledger : List (Debt α)) {m : α}
    (h : covered G c m) : covered G (tailCtx c evs ledger) m := by
  obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := h
  exact ⟨e, List.mem_append_left _ he, h1, h2, h3, h4, h5⟩

/-- Участок метода не зависит от записей борта. -/
theorem sliceM_tail {α : Type} (c : Ctx α) (evs : List (Evidence α)) (ledger : List (Debt α))
    {x y : α} (h : sliceM c x y) : sliceM (tailCtx c evs ledger) x y := h

/-- Участок петли сохраняется при добавлении записей борта. -/
theorem sliceL_tail {α : Type} (c : Ctx α) (evs : List (Evidence α)) (ledger : List (Debt α))
    {k : Option ℕ} {x y : α} (h : sliceL c k x y) : sliceL (tailCtx c evs ledger) k x y := by
  have e1 : (tailCtx c evs ledger).materialOf = c.materialOf := rfl
  have e2 : (tailCtx c evs ledger).evs = c.evs ++ evs := rfl
  unfold sliceL at h ⊢
  rw [e1, e2]
  cases hx : c.materialOf x <;> cases k <;> simp only [hx] at h ⊢
  obtain ⟨h1, f, hf, h2⟩ := h
  exact ⟨h1, f, List.mem_append_left _ hf, h2⟩

/-- T-REFUTED-TAIL: опровержение в цепочке типа сохраняется на любом борту. -/
theorem T_REFUTED_TAIL {α : Type} (c : Ctx α) (evs : List (Evidence α))
    (ledger : List (Debt α)) {s y : α} (h : refutedAt c s y) :
    refutedAt (tailCtx c evs ledger) s y := by
  have hS : ∀ o : Option α, onCellM c o y → onCellM (tailCtx c evs ledger) o y := by
    intro o ho; cases o <;> exact ho
  have hL : ∀ (k : Option ℕ) (o : Option α), onCellL c k o y →
      onCellL (tailCtx c evs ledger) k o y := by
    intro k o ho
    cases o with
    | none => trivial
    | some x => exact sliceL_tail c evs ledger ho
  rcases h with ⟨m, hm, e, he, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ |
    ⟨m, hm, e, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ |
    ⟨m, hm, e, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · exact Or.inl ⟨m, List.mem_append_left _ hm, e, List.mem_append_left _ he, h1, h2, h3, h4,
      h5, h6, h7, hS _ h8, h9⟩
  · exact Or.inr (Or.inl ⟨m, List.mem_append_left _ hm, e, List.mem_append_left _ he, h1, h2,
      h3, h4, h5, h6, h7, h8, h9, hS _ h10, h11⟩)
  · exact Or.inr (Or.inr ⟨m, List.mem_append_left _ hm, e, List.mem_append_left _ he, h1, h2,
      h3, h4, h5, h6, h7, h8, h9, hL _ _ h10, h11⟩)

/-- T-SLICE-UNKNOWN (v0.3.11): материал зоны ошибки неизвестен — участок не сужается,
блокируется весь метод и вся модель петли (ветка ЦД, контекст И). -/
theorem T_SLICE_UNKNOWN {α : Type} (c : Ctx α) {x : α} (h : c.materialOf x = none) (y : α) :
    sliceM c x y ∧ ∀ k, sliceL c k x y := by
  refine ⟨?_, fun k => ?_⟩
  · simp [sliceM, h]
  · cases k <;> simp [sliceL, h]

/-- T-SLICE-NARROW: зона другого известного материала опровержением не блокируется. -/
theorem T_SLICE_NARROW {α : Type} (c : Ctx α) {x y : α} {p q : String} {S : Finset ℕ}
    (hx : c.materialOf x = some p) (hfx : c.featuresOf x = some S)
    (hy : c.materialOf y = some q) (hpq : p ≠ q) :
    ¬ sliceM c x y ∧ ∀ k : ℕ, ¬ sliceL c (some k) x y := by
  refine ⟨?_, fun k => ?_⟩
  · simp [sliceM, hx, hfx, hy, Ne.symm hpq]
  · simp [sliceL, hx, hy, Ne.symm hpq]

/-! ### Привязка чисел решения к узлам графа и записям борта

Числа решения не авторские: каждое берётся из узла, который лежит в стопке ячейки
и потому проходит единый вердикт (покрытие свидетельствами, источник правила, роли),
или из записи осмотра борта. Связь «узел → число» объявляется; её вычисление —
задача моделей вне ядра. -/

/-- Узлы, из которых берутся числа решения. -/
structure Binding (α : Type) where
  /-- Метод оценки размера без зачистки (модель, проверенная сравнением с замером). -/
  sizing : α
  /-- Цифровое SRM на базе двойника: модель, выведенная из прочностного расчёта по сетке
  опасных сечений; выходы — допустимая потеря материала по детали и правило разделимости
  питтингов. Покрывается свидетельством сверки с расчётом и бумажным SRM. -/
  strength : α
  /-- Модель петли → q, g, B; область применимости — классы микросреды. -/
  loop : α
  /-- Одобренная процедура цифрового двойника (норма; одобряет регулятор). -/
  procedure : α
  /-- Цепочка записей истории борта (Д3): записи есть только как результат решений. -/
  ledger : α
  /-- Октантное дерево из мастер-модели (Д4): привязка ячейки к детали, признакам и
  критическим сечениям. -/
  geometry : α
  /-- Модель класса среды ячейки — цифровой CPCP мастер-ЦД (модель → данные повреждений →
  модель). В 0.3 узел висит долгом sorry_fw (владелец — мастер-ЦД, 0.4). -/
  environment : α

/-- Требования к узлам привязки: узел и его вид. -/
def Binding.reqs {α : Type} (b : Binding α) : List (α × NodeKind) :=
  [(b.sizing, NodeKind.model), (b.strength, NodeKind.model), (b.loop, NodeKind.model),
   (b.procedure, NodeKind.norm), (b.ledger, NodeKind.norm), (b.geometry, NodeKind.norm),
   (b.environment, NodeKind.model)]

section Full

variable {α : Type} [DecidableEq α]

/-- Привязка корректна: каждый узел нужного вида, в графе и в стопке ячейки. -/
abbrev Bound (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) : Prop :=
  ∀ p ∈ b.reqs, c.kind p.1 = p.2 ∧ p.1 ∈ G.nodes ∧ p.1 ∈ basisC G cell

/-- Оценка глубины взята из issue report этого борта по этой ячейке, сделанного методом
оценки из привязки (без указания метода оценка неопровержима — не принимается). -/
abbrev reportOK (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) : Prop :=
  ∃ e ∈ c.evs, e.kind = EvKind.inspection ∧ e.source = d.report ∧ e.source ≠ "" ∧
    e.tail = d.tail ∧ e.cell = some cell ∧ e.method = some b.sizing ∧ e.depth = some d.depth

omit [DecidableEq α] in
/-- T-TAIL-REPORT: запись issue report не теряется при добавлении данных борта. -/
theorem T_TAIL_REPORT (c : Ctx α) (evs : List (Evidence α)) (ledger : List (Debt α))
    {cell : α} {b : Binding α} {d : DamageCase} (h : reportOK c cell b d) :
    reportOK (tailCtx c evs ledger) cell b d := by
  obtain ⟨e, he, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨e, List.mem_append_left _ he, h1, h2, h3, h4, h5, h6, h7⟩

/-- Класс микросреды ячейки выдан моделью класса среды (мастер-ЦД) и входит в область модели
петли; ни одна запись по ячейке не указывает класс вне области. -/
abbrev classOK (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) : Prop :=
  (∃ e ∈ c.evs, e.tail = d.tail ∧ e.cell = some cell ∧ e.envClass ≠ none ∧
    e.classBy = some b.environment) ∧
  (∀ e ∈ c.evs, e.tail = d.tail → e.cell = some cell →
    e.envClass = none ∨ ∃ k ∈ c.modelClasses b.loop, e.envClass = some k)

/-- Конструктивные признаки ячейки известны и входят в область модели петли и модели
прочности (пункт 6). -/
def featureOK (c : Ctx α) (cell : α) (b : Binding α) : Prop :=
  match c.featuresOf cell with
  | some S => S ⊆ c.modelFeatures b.loop ∧ S ⊆ c.modelFeatures b.strength
  | none => False

instance (c : Ctx α) (cell : α) (b : Binding α) : Decidable (featureOK c cell b) := by
  unfold featureOK; split <;> infer_instance

/-- Остаток допустимой потери случая плюс уже снятый материал — допуск цифрового SRM детали
ячейки (деталь — по октантному дереву). -/
def allowOK (c : Ctx α) (cell : α) (d : DamageCase) : Prop :=
  match c.partOf cell with
  | some p => c.allowable p = some (d.aCrit + d.removed)
  | none => False

instance (c : Ctx α) (cell : α) (d : DamageCase) : Decidable (allowOK c cell d) := by
  unfold allowOK; split <;> infer_instance

omit [DecidableEq α] in
theorem allowOK_of (c : Ctx α) (cell : α) (d : DamageCase) {p : String}
    (h1 : c.partOf cell = some p) (h2 : c.allowable p = some (d.aCrit + d.removed)) :
    allowOK c cell d := by
  unfold allowOK
  rw [h1]
  exact h2

/-- Доминирующий питтинг записи `e` не мешает ячейке: это та же ячейка, или повреждение там
закрыто ремонтом не раньше даты находки, или питтинги разделимы по правилу цифрового SRM. -/
def sepWith (c : Ctx α) (cell : α) (d : DamageCase) (e : Evidence α) : Prop :=
  match e.cell with
  | some c' => c' = cell ∨
      (∃ r ∈ c.evs, r.kind = EvKind.repair ∧ r.tail = d.tail ∧ r.cell = some c' ∧
        e.date ≤ r.date) ∨
      c.separate cell c' = true
  | none => True

instance (c : Ctx α) (cell : α) (d : DamageCase) (e : Evidence α) :
    Decidable (sepWith c cell d e) := by
  unfold sepWith; split <;> infer_instance

/-- Разделимость: каждая находка этого борта (запись осмотра с ячейкой, с оценкой глубины
или без) не мешает ячейке. -/
abbrev sepOK (c : Ctx α) (cell : α) (d : DamageCase) : Prop :=
  ∀ e ∈ c.evs, e.kind = EvKind.inspection → e.tail = d.tail → sepWith c cell d e

/-! ### v0.3.11. Сертификат — граница, не план

Двойник — градусник: сертификат задаёт границу «не более N циклов и не позднее D дней».
Как уложить её в программу ТО — решение эксплуатанта и ИТП; программа ТО в канон не входит
(v0.3.6–0.3.10: условие покрытия задачей программы, снято по итогам пятого прогона). -/

/-! ### v0.3.6. Память ячейки (пункт 3)

История ячейки борта ведётся записями `baseline` (с какого момента история известна),
`repair` (коррозия удалена ремонтом) и `dtAdmit` (допуск двойника со стопкой решения).
Неизвестная история — разрыв: допуска нет. Повторное поражение — находка в ячейке, где
коррозия уже удалялась ремонтом, — ремонт по борту и флаг эскалации в CPCP. Мероприятие
по флоту (конструктивное изменение, сокращение интервалов) — не решение двойника: в решении
его нет. -/

/-- История ячейки борта известна: есть запись исходного состояния с источником. -/
abbrev histKnown (c : Ctx α) (cell : α) (d : DamageCase) : Prop :=
  ∃ e ∈ c.evs, e.kind = EvKind.baseline ∧ e.tail = d.tail ∧ e.cell = some cell ∧
    e.source ≠ ""

/-- Повторное поражение: по этой ячейке этого борта есть запись ремонта. Источник не
требуется: при сомнении запись считается (ошибка в сторону ремонта). -/
abbrev repeatC (c : Ctx α) (cell : α) (d : DamageCase) : Prop :=
  ∃ e ∈ c.evs, e.kind = EvKind.repair ∧ e.tail = d.tail ∧ e.cell = some cell

instance (c : Ctx α) (cell : α) (d : DamageCase) : Decidable (repeatC c cell d) := by
  unfold repeatC; infer_instance

/-- Решение двойника по ячейке: исход, разрешение, флаг эскалации в CPCP.
Полей задач и мероприятий по флоту нет: двойник их не создаёт. -/
structure Disposition where
  outcome : Outcome
  permit : Option Permit
  escalate : Bool

/-- Решение: исход и разрешение — по повреждению; флаг CPCP — при повторном поражении.
Флаг не отказ: допуск при повторении ограничен условиями `thickOK` и `classFresh`. -/
def dispose (c : Ctx α) (cell : α) (d : DamageCase) : Disposition :=
  ⟨d.outcome, d.permit, decide (repeatC c cell d)⟩

theorem dispose_allow (c : Ctx α) (cell : α) (d : DamageCase)
    (h : d.outcome = Outcome.allow) : (dispose c cell d).outcome = Outcome.allow := h

/-- T-REPEAT-FLAG: повторное поражение — флаг эскалации в CPCP. -/
theorem T_REPEAT_FLAG (c : Ctx α) (cell : α) (d : DamageCase) (h : repeatC c cell d) :
    (dispose c cell d).escalate = true :=
  decide_eq_true h

/-- T-FLAG-IFF-REPEAT: флаг поднят тогда и только тогда, когда поражение повторное.
Повторения без флага нет, флага без повторения нет. -/
theorem T_FLAG_IFF_REPEAT (c : Ctx α) (cell : α) (d : DamageCase) :
    (dispose c cell d).escalate = true ↔ repeatC c cell d :=
  decide_eq_true_iff

/-- T-DISPOSE-ALLOW: допуск в решении — это допуск по повреждению. -/
theorem T_DISPOSE_ALLOW (c : Ctx α) (cell : α) (d : DamageCase)
    (h : (dispose c cell d).outcome = Outcome.allow) : d.outcome = Outcome.allow := h

/-- Текущая толщина: снятый материал неотрицателен, остаток допустимой потери положителен, и
снятый материал не меньше записанного любым ремонтом ячейки, кроме ремонтов до замены. -/
abbrev thickOK (c : Ctx α) (cell : α) (d : DamageCase) : Prop :=
  0 ≤ d.removed ∧ 0 < d.aCrit ∧
  ∀ r ∈ c.evs, r.kind = EvKind.repair → r.tail = d.tail → r.cell = some cell →
    (∃ r' ∈ c.evs, r'.kind = EvKind.repair ∧ r'.tail = d.tail ∧ r'.cell = some cell ∧
      r'.replaced = true ∧ r.date < r'.date) ∨ r.removed ≤ d.removed

/-- Предохранитель повторного поражения: после каждого ремонта ячейки класс микросреды
пересчитан моделью класса среды позже ремонта (среда, не удержавшая защиту, оценена заново). -/
abbrev classFresh (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) : Prop :=
  ∀ r ∈ c.evs, r.kind = EvKind.repair → r.tail = d.tail → r.cell = some cell →
    ∃ e ∈ c.evs, e.tail = d.tail ∧ e.cell = some cell ∧ e.envClass ≠ none ∧
      e.classBy = some b.environment ∧ r.date < e.date

/-! ### v0.3.6. Продление двойника только через разработчика (пункт 5)

На плановом осмотре зоны допуск истекает: либо ремонт, либо новый допуск. Новый допуск по
ячейке, где допуск уже выдавался, требует в стопке нового узла-анализа разработчика,
которого не было в стопке прежнего решения. Та же модель на новых данных — не основание. -/

/-- Каждый прежний допуск по ячейке борта перекрыт новым анализом разработчика. -/
abbrev renewOK (G : Graph α) (c : Ctx α) (cell : α) (d : DamageCase) : Prop :=
  ∀ e ∈ c.evs, e.kind = EvKind.dtAdmit → e.tail = d.tail → e.cell = some cell →
    ∃ s ∈ basisC G cell, s ∉ e.stack ∧ c.kind s = NodeKind.model ∧ c.role s = Role.developer

/-- Вид коррозии из записи осмотра входит в области метода и петли. -/
def typeIn (o : Option ℕ) (S T : Finset ℕ) : Prop :=
  match o with
  | some k => k ∈ S ∧ k ∈ T
  | none => False

instance (o : Option ℕ) (S T : Finset ℕ) : Decidable (typeIn o S T) := by
  unfold typeIn; split <;> infer_instance

/-- Вид коррозии (v0.3.11): issue report случая указывает вид, и он входит в область метода
оценки и модели петли. Другой механизм — нет допуска (механизм без канона). -/
abbrev typeOK (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) : Prop :=
  ∃ e ∈ c.evs, e.kind = EvKind.inspection ∧ e.source = d.report ∧ e.tail = d.tail ∧
    e.cell = some cell ∧ typeIn e.ctype (c.modelTypes b.sizing) (c.modelTypes b.loop)

/-- Полный допуск: единый вердикт стопки ячейки, привязка чисел к узлам, глубина из
issue report, класс микросреды и конструктивные признаки в области моделей, допуск SRM
детали, ячейка не в критическом сечении, разделимость, известная история ячейки, новое
основание при повторном допуске, допуск в решении, текущая толщина и свежий класс среды. -/
structure FullAdmit (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase) :
    Prop where
  verdict : Verdict G c cell
  bound : Bound G c cell b
  report : reportOK c cell b d
  cls : classOK c cell b d
  feature : featureOK c cell b
  part : allowOK c cell d
  noncrit : c.critical cell = some false
  sep : sepOK c cell d
  hist : histKnown c cell d
  renew : renewOK G c cell d
  allow : (dispose c cell d).outcome = Outcome.allow
  thick : thickOK c cell d
  fresh : classFresh c cell b d
  /-- Материал зоны известен (участок блокировки определён). -/
  mat : c.materialOf cell ≠ none
  /-- Вид коррозии в области моделей. -/
  ctype : typeOK c cell b d
  /-- Метод и петля не опровергнуты на участке зоны. -/
  unrefuted : ¬ refutedAt c b.sizing cell ∧ ¬ refutedAt c b.loop cell

/-- T-FULL-SAFE (К1): полный допуск безопасен — истинный размер повреждения не достигает
критического (T-ADMIT-SAFE). Гипотезы теоремы — допущения сертификата:
`hmeas` — Д2 (истинная глубина в пределах погрешности метода оценки),
`hstep` — Д1 (развитие повреждения подчинено модели петли). -/
theorem T_FULL_SAFE (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (hf : FullAdmit G c cell b d) (a : ℕ → ℚ) (h0 : 0 ≤ a 0)
    (hmeas : |a 0 - d.depth.value| ≤ d.depth.tol)
    (hstep : ∀ n, a (n + 1) ≤ d.loop.q * a n + d.loop.g) : ∀ n, a n ≤ d.aCrit :=
  T_ADMIT_SAFE d (T_DISPOSE_ALLOW c cell d hf.allow) a h0 hmeas hstep

/-- T-FULL-PROCEDURE: пока одобрение процедуры висит долгом, полного допуска нет. -/
theorem T_FULL_PROCEDURE (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) {dbt : Debt α}
    (hd : dbt ∈ c.ledger) (ho : dbt.origin = some b.procedure) : ¬ FullAdmit G c cell b d := by
  intro hf
  have hp : (b.procedure, NodeKind.norm) ∈ b.reqs := by simp [Binding.reqs]
  obtain ⟨-, hn, hbs⟩ := hf.bound _ hp
  exact T_V_DEBT G c hn hd ho (basisC_sound G cell hbs) hf.verdict

/-- T-FULL-SIZING: метод оценки размера без проверяющих свидетельств — полного допуска нет. -/
theorem T_FULL_SIZING (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ¬ covered G c b.sizing) : ¬ FullAdmit G c cell b d := by
  intro hf
  have hp : (b.sizing, NodeKind.model) ∈ b.reqs := by simp [Binding.reqs]
  obtain ⟨hk, hn, hbs⟩ := hf.bound _ hp
  exact T_V_UNCOVERED G c hn hk h (basisC_sound G cell hbs) hf.verdict

/-- T-FULL-LEDGER (Д3): допущение о полноте цепочки записей не зарегистрировано в регистре A —
полного допуска нет. -/
theorem T_FULL_LEDGER (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : c.st b.ledger = Status.assumption) (ha : b.ledger ∉ c.areg) :
    ¬ FullAdmit G c cell b d := by
  intro hf
  have hp : (b.ledger, NodeKind.norm) ∈ b.reqs := by simp [Binding.reqs]
  obtain ⟨-, hn, hbs⟩ := hf.bound _ hp
  exact T_V_ASSUME G c hn h ha (basisC_sound G cell hbs) hf.verdict

/-- T-FULL-REPORT: оценка глубины не подтверждена записью issue report — полного допуска нет. -/
theorem T_FULL_REPORT (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ¬ reportOK c cell b d) : ¬ FullAdmit G c cell b d :=
  fun hf => h hf.report

/-- T-FULL-CLASS: осмотр указал класс микросреды вне области модели — полного допуска нет. -/
theorem T_FULL_CLASS (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    {e : Evidence α} {k : ℕ} (he : e ∈ c.evs) (ht : e.tail = d.tail)
    (hc : e.cell = some cell) (hk : e.envClass = some k) (hout : k ∉ c.modelClasses b.loop) :
    ¬ FullAdmit G c cell b d := by
  intro hf
  obtain ⟨-, hall⟩ := hf.cls
  rcases hall e he ht hc with h0 | ⟨k', hk', hek'⟩
  · rw [hk] at h0
    exact absurd h0 (by simp)
  · rw [hk] at hek'
    have hkk : k = k' := Option.some.inj hek'
    exact hout (hkk ▸ hk')

/-- T-FULL-NOCLASS: класс микросреды ячейки не установлен — полного допуска нет. -/
theorem T_FULL_NOCLASS (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ∀ e ∈ c.evs, e.tail = d.tail → e.cell = some cell → e.envClass = none) :
    ¬ FullAdmit G c cell b d := by
  intro hf
  obtain ⟨⟨e, he, ht, hc, hne, -⟩, -⟩ := hf.cls
  exact hne (h e he ht hc)

/-- T-FULL-CLASS-SOURCE (v0.3.13): ни одна запись по ячейке не несёт класса, выданного моделью
класса среды (например, класс установлен только осмотром), — полного допуска нет. -/
theorem T_FULL_CLASS_SOURCE (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase)
    (h : ∀ e ∈ c.evs, e.tail = d.tail → e.cell = some cell → e.envClass ≠ none →
      e.classBy ≠ some b.environment) :
    ¬ FullAdmit G c cell b d := by
  intro hf
  obtain ⟨⟨e, he, ht, hc, hne, hby⟩, -⟩ := hf.cls
  exact h e he ht hc hne hby

/-- T-FULL-ENVIRONMENT (v0.3.13): пока модель класса среды (мастер-ЦД) висит долгом, полного
допуска нет. В 0.3 это долг sorry_fw с владельцем «мастер-ЦД, 0.4». -/
theorem T_FULL_ENVIRONMENT (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) {dbt : Debt α}
    (hd : dbt ∈ c.ledger) (ho : dbt.origin = some b.environment) :
    ¬ FullAdmit G c cell b d := by
  intro hf
  have hp : (b.environment, NodeKind.model) ∈ b.reqs := by simp [Binding.reqs]
  obtain ⟨-, hn, hbs⟩ := hf.bound _ hp
  exact T_V_DEBT G c hn hd ho (basisC_sound G cell hbs) hf.verdict

/-- T-FULL-FEATURE-UNKNOWN: конструктивные признаки ячейки неизвестны — полного допуска нет. -/
theorem T_FULL_FEATURE_UNKNOWN (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) (h : c.featuresOf cell = none) : ¬ FullAdmit G c cell b d := by
  intro hf
  have hfe := hf.feature
  unfold featureOK at hfe
  rw [h] at hfe
  exact hfe

/-- T-FULL-FEATURE-OUT: признак ячейки вне области модели петли или модели прочности —
полного допуска нет. -/
theorem T_FULL_FEATURE_OUT (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) {S : Finset ℕ} {k : ℕ} (h : c.featuresOf cell = some S) (hk : k ∈ S)
    (hout : k ∉ c.modelFeatures b.loop ∨ k ∉ c.modelFeatures b.strength) :
    ¬ FullAdmit G c cell b d := by
  intro hf
  have hfe : S ⊆ c.modelFeatures b.loop ∧ S ⊆ c.modelFeatures b.strength := by
    have h0 := hf.feature
    unfold featureOK at h0
    rw [h] at h0
    exact h0
  rcases hout with ho | ho
  · exact ho (hfe.1 hk)
  · exact ho (hfe.2 hk)

/-- T-FULL-PART-UNKNOWN: деталь ячейки неизвестна — полного допуска нет. -/
theorem T_FULL_PART_UNKNOWN (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) (h : c.partOf cell = none) : ¬ FullAdmit G c cell b d := by
  intro hf
  have h0 := hf.part
  unfold allowOK at h0
  rw [h] at h0
  exact h0

/-- T-FULL-ALLOW-MISMATCH: допустимая потеря материала случая не равна допуску SRM детали
ячейки (например, взят допуск соседней детали) — полного допуска нет. -/
theorem T_FULL_ALLOW_MISMATCH (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) {p : String} (h : c.partOf cell = some p)
    (hne : c.allowable p ≠ some (d.aCrit + d.removed)) : ¬ FullAdmit G c cell b d := by
  intro hf
  have h0 := hf.part
  unfold allowOK at h0
  rw [h] at h0
  exact hne h0

/-- T-FULL-CRITICAL: ячейка в критическом сечении с ограниченным ресурсом или признак
неизвестен — полного допуска нет (связанная петля «питтинг ↔ трещина» — 0.5, Г8). -/
theorem T_FULL_CRITICAL (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) (h : c.critical cell ≠ some false) : ¬ FullAdmit G c cell b d :=
  fun hf => h hf.noncrit

/-- T-FULL-SEP: рядом незакрытый доминирующий питтинг, не разделимый с ячейкой по правилу
цифрового SRM, — полного допуска нет (объединённое повреждение двойник не оценивает). -/
theorem T_FULL_SEP (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ¬ sepOK c cell d) : ¬ FullAdmit G c cell b d :=
  fun hf => h hf.sep

/-- T-FULL-REFUTED: метод оценки опровергнут на участке зоны — полного допуска нет. -/
theorem T_FULL_REFUTED (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : refutedAt c b.sizing cell) : ¬ FullAdmit G c cell b d :=
  fun hf => hf.unrefuted.1 h

/-- T-FULL-REFUTED-FLEET: опровержение в цепочке типа — на участке допуска нет ни на одном
борту парка. -/
theorem T_FULL_REFUTED_FLEET (G : Graph α) (c : Ctx α) (b : Binding α) (cell : α)
    (h : refutedAt c b.sizing cell) (evs : List (Evidence α)) (ledger : List (Debt α))
    (d : DamageCase) : ¬ FullAdmit G (tailCtx c evs ledger) cell b d :=
  T_FULL_REFUTED G _ cell b d (T_REFUTED_TAIL c evs ledger h)

/-- T-FULL-REFUTED-LOOP: модель петли опровергнута на участке зоны — полного допуска нет. -/
theorem T_FULL_REFUTED_LOOP (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) (h : refutedAt c b.loop cell) : ¬ FullAdmit G c cell b d :=
  fun hf => hf.unrefuted.2 h

/-- T-FULL-REFUTED-LOOP-FLEET: то же по парку. -/
theorem T_FULL_REFUTED_LOOP_FLEET (G : Graph α) (c : Ctx α) (b : Binding α) (cell : α)
    (h : refutedAt c b.loop cell) (evs : List (Evidence α)) (ledger : List (Debt α))
    (d : DamageCase) : ¬ FullAdmit G (tailCtx c evs ledger) cell b d :=
  T_FULL_REFUTED_LOOP G _ cell b d (T_REFUTED_TAIL c evs ledger h)

/-- T-FULL-MATERIAL-UNKNOWN: материал зоны неизвестен — полного допуска нет (контекст И). -/
theorem T_FULL_MATERIAL_UNKNOWN (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) (h : c.materialOf cell = none) : ¬ FullAdmit G c cell b d :=
  fun hf => hf.mat h

/-- T-FULL-TYPE: вид коррозии не указан или вне области моделей — полного допуска нет. -/
theorem T_FULL_TYPE (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ¬ typeOK c cell b d) : ¬ FullAdmit G c cell b d :=
  fun hf => h hf.ctype

/-- T-HIST-UNKNOWN: история ячейки борта неизвестна — полного допуска нет. -/
theorem T_HIST_UNKNOWN (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ¬ histKnown c cell d) : ¬ FullAdmit G c cell b d :=
  fun hf => h hf.hist

/-- T-FULL-THICK: снятый ремонтами материал не учтён или запас исчерпан — полного допуска
нет. -/
theorem T_FULL_THICK (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ¬ thickOK c cell d) : ¬ FullAdmit G c cell b d :=
  fun hf => h hf.thick

/-- T-FULL-CLASS-STALE: после ремонта класс микросреды моделью класса среды не пересчитан —
полного допуска нет. -/
theorem T_FULL_CLASS_STALE (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) (h : ¬ classFresh c cell b d) : ¬ FullAdmit G c cell b d :=
  fun hf => h hf.fresh

/-- T-NO-SELF-RENEW: прежний допуск по ячейке, стопка которого содержит всю нынешнюю стопку
(новых узлов нет), — нового допуска нет. -/
theorem T_NO_SELF_RENEW (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (h : ∃ e ∈ c.evs, e.kind = EvKind.dtAdmit ∧ e.tail = d.tail ∧ e.cell = some cell ∧
      basisC G cell ⊆ e.stack) : ¬ FullAdmit G c cell b d := by
  intro hf
  obtain ⟨e, he, hk, ht, hc, hsub⟩ := h
  obtain ⟨s, hs, hns, -, -⟩ := hf.renew e he hk ht hc
  exact hns (hsub hs)

/-! ### Записи выводятся (пункт 2 обсуждения): запись допуска порождается решением

Запись в истории есть только как результат решения; её содержание не пишется отдельно.
Запись допуска несёт стопку решения — вычисленную стопку ячейки. -/

/-- Запись допуска, порождаемая решением по ячейке на графе G при наработке `u`, дате `t` и
классе микросреды `k`: стопка решения, узлы метода и петли, коридор решения, предел
сертификата. -/
def admitRecord (G : Graph α) (cell : α) (b : Binding α) (d : DamageCase) (src : String)
    (u t : ℕ) (k : Option ℕ) : Evidence α :=
  { node := cell, kind := EvKind.dtAdmit, covers := ∅, value := 0, finding := none,
    tail := d.tail, source := src, cell := some cell, stack := basisC G cell, envClass := k,
    usage := u, date := t, method := some b.sizing, loopNode := some b.loop,
    ceiling := some (d.depth.worst + d.loop.B), permCycles := d.maxCycles,
    permDays := d.maxDays }

/-- История борта после допуска: запись решения добавлена в цепочку. -/
def afterAdmit (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α) (d : DamageCase)
    (src : String) (u t : ℕ) (k : Option ℕ) : Ctx α :=
  tailCtx c [admitRecord G cell b d src u t k] []

/-- T-DERIVED-NO-RENEW: после допуска на графе G любое новое решение по той же ячейке того
же борта на том же графе допуска не даёт — нужен новый анализ разработчика. -/
theorem T_DERIVED_NO_RENEW (G : Graph α) (c : Ctx α) (cell : α) (b b' : Binding α)
    (d d' : DamageCase) (src : String) (u t : ℕ) (k : Option ℕ) (ht : d'.tail = d.tail) :
    ¬ FullAdmit G (afterAdmit G c cell b d src u t k) cell b' d' :=
  T_NO_SELF_RENEW G (afterAdmit G c cell b d src u t k) cell b' d'
    ⟨admitRecord G cell b d src u t k,
      (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)) :
        admitRecord G cell b d src u t k ∈ c.evs ++ [admitRecord G cell b d src u t k]),
      rfl, ht.symm, rfl, Finset.Subset.refl _⟩

/-- T-FLIGHT-REFUTE-METHOD (случай 12): после допуска замер или оценка с источником по той же
ячейке того же борта, в пределах сертификата, достоверно выше коридора решения, —
метод оценки опровергнут на участке метода зоны допуска (зона y того же участка). -/
theorem T_FLIGHT_REFUTE_METHOD (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) (src : String) (u t : ℕ) (k : Option ℕ) {m : Evidence α} {y : α}
    (hm : m ∈ c.evs) (hk : m.kind = EvKind.cleaned ∨ m.kind = EvKind.inspection)
    (hs : m.source ≠ "") (ht : m.tail = d.tail) (hc : m.cell = some cell)
    (hu : u ≤ m.usage) (hu' : m.usage ≤ u + d.maxCycles) (hd : m.date ≤ t + d.maxDays)
    (hy : sliceM c cell y) (hx : exceeds (some (d.depth.worst + d.loop.B)) m.depth) :
    refutedAt (afterAdmit G c cell b d src u t k) b.sizing y :=
  Or.inr (Or.inl ⟨m, List.mem_append_left _ hm, admitRecord G cell b d src u t k,
    List.mem_append_right _ (List.mem_singleton_self _), hk, hs, rfl, rfl, ht.symm,
    hc.symm, hu, hu', hd, sliceM_tail c _ [] hy, hx⟩)

/-- T-FLIGHT-REFUTE-LOOP: тот же замер опровергает модель петли решения на участке петли. -/
theorem T_FLIGHT_REFUTE_LOOP (G : Graph α) (c : Ctx α) (cell : α) (b : Binding α)
    (d : DamageCase) (src : String) (u t : ℕ) (k : Option ℕ) {m : Evidence α} {y : α}
    (hm : m ∈ c.evs) (hk : m.kind = EvKind.cleaned ∨ m.kind = EvKind.inspection)
    (hs : m.source ≠ "") (ht : m.tail = d.tail) (hc : m.cell = some cell)
    (hu : u ≤ m.usage) (hu' : m.usage ≤ u + d.maxCycles) (hd : m.date ≤ t + d.maxDays)
    (hy : sliceL c k cell y) (hx : exceeds (some (d.depth.worst + d.loop.B)) m.depth) :
    refutedAt (afterAdmit G c cell b d src u t k) b.loop y :=
  Or.inr (Or.inr ⟨m, List.mem_append_left _ hm, admitRecord G cell b d src u t k,
    List.mem_append_right _ (List.mem_singleton_self _), hk, hs, rfl, rfl, ht.symm,
    hc.symm, hu, hu', hd, sliceL_tail c _ [] hy, hx⟩)

end Full

/-! ### Осмотры после допуска (контур K)

v0.3.6: пересмотр не продлевает
допуск: допуск после пересмотра — это исходный допуск с тем же сроком (T-RECHECK-ALLOW).
Каждый осмотр — оценка глубины с погрешностью. Допуск сохраняется, только если
ни один осмотр не опровергает модель (нижний край не выше потолка) и не выходит
за критический размер (верхний край не выше критического). -/

/-- Результаты контрольных осмотров согласуются с моделью и безопасны. -/
abbrev obsOK (d : DamageCase) (obs : List Meas) : Prop :=
  ∀ m ∈ obs, m.value - m.tol ≤ d.depth.worst + d.loop.B ∧ m.value + m.tol ≤ d.aCrit

/-- Пересмотр решения по результатам контрольных осмотров. -/
def DamageCase.recheck (d : DamageCase) (obs : List Meas) : Outcome :=
  if d.admitOK ∧ obsOK d obs then Outcome.allow else Outcome.repair

/-- T-RECHECK-ALLOW: допуск после пересмотра — это допуск исходного решения;
к нему применима T-ADMIT-SAFE. -/
theorem T_RECHECK_ALLOW (d : DamageCase) (obs : List Meas)
    (h : d.recheck obs = Outcome.allow) : d.outcome = Outcome.allow := by
  unfold DamageCase.recheck at h
  split_ifs at h with hc
  exact (T_OUTCOME_ADMIT d).mpr hc.1

/-- T-RECHECK-KEEP: согласованные осмотры сохраняют допуск. -/
theorem T_RECHECK_KEEP (d : DamageCase) (obs : List Meas) (h1 : d.admitOK)
    (h2 : obsOK d obs) : d.recheck obs = Outcome.allow := by
  unfold DamageCase.recheck
  split_ifs with hc
  all_goals first
    | rfl
    | exact absurd ⟨h1, h2⟩ hc

/-- T-CONTROL-REFUTE: осмотр, нижний край которого выше потолка модели, опровергает
модель — ремонт. -/
theorem T_CONTROL_REFUTE (d : DamageCase) (obs : List Meas) {m : Meas} (hm : m ∈ obs)
    (hlt : d.depth.worst + d.loop.B < m.value - m.tol) : d.recheck obs = Outcome.repair := by
  unfold DamageCase.recheck
  split_ifs with hc
  all_goals first
    | exact absurd (hc.2 m hm).1 (not_le.mpr hlt)
    | rfl

/-- T-CONTROL-UNSAFE: осмотр, верхний край которого выше критического размера, — ремонт. -/
theorem T_CONTROL_UNSAFE (d : DamageCase) (obs : List Meas) {m : Meas} (hm : m ∈ obs)
    (hlt : d.aCrit < m.value + m.tol) : d.recheck obs = Outcome.repair := by
  unfold DamageCase.recheck
  split_ifs with hc
  all_goals first
    | exact absurd (hc.2 m hm).2 (not_le.mpr hlt)
    | rfl

/-- T-CONTROL-NO-FALSE-ALARM: если повреждение развивается по затухающей петле, честный
осмотр никогда не опровергает модель. -/
theorem T_CONTROL_NO_FALSE_ALARM (d : DamageCase) (hL : d.loop.ok) (a : ℕ → ℚ)
    (h0 : 0 ≤ a 0) (hmeas : |a 0 - d.depth.value| ≤ d.depth.tol)
    (hstep : ∀ n, a (n + 1) ≤ d.loop.q * a n + d.loop.g) (n : ℕ) (m : Meas)
    (hm : |a n - m.value| ≤ m.tol) : m.value - m.tol ≤ d.depth.worst + d.loop.B := by
  have hb := T_LOOP_BOUND d.loop hL a h0 hstep n
  have hw := T_MEAS_WORST d.depth (a 0) hmeas
  have hl := (abs_le.mp hm).1
  linarith

/-- T-FLIGHT-NO-FALSE-ALARM (v0.3.11): при допущениях Д1 и Д2 (повреждение развивается по
затухающей петле, начальная глубина в пределах погрешности метода) честный замер после
полёта никогда не выходит за коридор решения: опровержение после полёта ложной тревоги не
даёт. -/
theorem T_FLIGHT_NO_FALSE_ALARM (d : DamageCase) (hL : d.loop.ok) (a : ℕ → ℚ)
    (h0 : 0 ≤ a 0) (hmeas : |a 0 - d.depth.value| ≤ d.depth.tol)
    (hstep : ∀ n, a (n + 1) ≤ d.loop.q * a n + d.loop.g) (n : ℕ) (m : Meas)
    (hm : |a n - m.value| ≤ m.tol) : ¬ exceeds (some (d.depth.worst + d.loop.B)) (some m) := by
  intro h
  change d.depth.worst + d.loop.B < m.value - m.tol at h
  have := T_CONTROL_NO_FALSE_ALARM d hL a h0 hmeas hstep n m hm
  linarith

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
#print axioms Canon.T_V_NOROLE
#print axioms Canon.T_REFUTE_NO_FALSE_ALARM
#print axioms Canon.T_V_COMPUTE
#print axioms Canon.envOf_le
#print axioms Canon.T_ENV_MONO
#print axioms Canon.T_ENV_NOMODELS
#print axioms Canon.T_CONFIRM
#print axioms Canon.T_REFUTE
#print axioms Canon.T_COVERAGE_LOCAL
#print axioms Canon.T_HISTORY_INERT
#print axioms Canon.T_LIFE_V
#print axioms Canon.T_LIFE_NOMODELS
#print axioms Canon.T_NO_SELF_EXTEND
#print axioms Canon.T_MEAS_WORST
#print axioms Canon.T_LOOP_BOUND
#print axioms Canon.T_LOOP_GROWING
#print axioms Canon.T_OUTCOME_ADMIT
#print axioms Canon.T_DEFAULT_REPAIR
#print axioms Canon.permit_of_allow
#print axioms Canon.permit_of_repair
#print axioms Canon.T_ADMIT_SAFE
#print axioms Canon.T_NO_WITNESS
#print axioms Canon.T_PERMIT_ADMIT
#print axioms Canon.T_TAIL_DEBT
#print axioms Canon.T_TAIL_COVER
#print axioms Canon.T_REFUTED_TAIL
#print axioms Canon.sliceM_tail
#print axioms Canon.sliceL_tail
#print axioms Canon.T_SLICE_UNKNOWN
#print axioms Canon.T_SLICE_NARROW
#print axioms Canon.T_TAIL_REPORT
#print axioms Canon.dispose_allow
#print axioms Canon.T_REPEAT_FLAG
#print axioms Canon.T_FLAG_IFF_REPEAT
#print axioms Canon.T_DISPOSE_ALLOW
#print axioms Canon.T_FULL_SAFE
#print axioms Canon.T_FULL_PROCEDURE
#print axioms Canon.T_FULL_SIZING
#print axioms Canon.T_FULL_LEDGER
#print axioms Canon.T_FULL_REPORT
#print axioms Canon.T_FULL_CLASS
#print axioms Canon.T_FULL_NOCLASS
#print axioms Canon.T_FULL_CLASS_SOURCE
#print axioms Canon.T_FULL_ENVIRONMENT
#print axioms Canon.T_FULL_FEATURE_UNKNOWN
#print axioms Canon.T_FULL_FEATURE_OUT
#print axioms Canon.allowOK_of
#print axioms Canon.T_FULL_PART_UNKNOWN
#print axioms Canon.T_FULL_ALLOW_MISMATCH
#print axioms Canon.T_FULL_CRITICAL
#print axioms Canon.T_FULL_SEP
#print axioms Canon.T_FULL_REFUTED
#print axioms Canon.T_FULL_REFUTED_FLEET
#print axioms Canon.T_FULL_REFUTED_LOOP
#print axioms Canon.T_FULL_REFUTED_LOOP_FLEET
#print axioms Canon.T_FULL_MATERIAL_UNKNOWN
#print axioms Canon.T_FULL_TYPE
#print axioms Canon.T_HIST_UNKNOWN
#print axioms Canon.T_FULL_THICK
#print axioms Canon.T_FULL_CLASS_STALE
#print axioms Canon.T_NO_SELF_RENEW
#print axioms Canon.T_DERIVED_NO_RENEW
#print axioms Canon.T_FLIGHT_REFUTE_METHOD
#print axioms Canon.T_FLIGHT_REFUTE_LOOP
#print axioms Canon.T_RECHECK_ALLOW
#print axioms Canon.T_RECHECK_KEEP
#print axioms Canon.T_CONTROL_REFUTE
#print axioms Canon.T_CONTROL_UNSAFE
#print axioms Canon.T_CONTROL_NO_FALSE_ALARM
#print axioms Canon.T_FLIGHT_NO_FALSE_ALARM
