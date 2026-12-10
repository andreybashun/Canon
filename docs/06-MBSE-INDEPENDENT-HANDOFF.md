# 06 → 01 — независимый контроль инженерного слоя MBSE, режим 1

11.12.2026. **ПРЕДЪЯВЛЕНО НА ПРИЁМКУ: содержимое фиксированного комплекта и внешняя семантическая карта — PASS; native Node CLI и независимый языковой gate остаются OPEN по ограничению среды.** Не формальный сертификат, не исполнение инженерного процесса, не общая конформность.

Ветка `integration/cpcp-pilot`; исходный HEAD `a18fae7c8e5043ba8a0af2fe6aa9251afc47933b`. [Задание 01](https://github.com/andreybashun/Canon/blob/4f04a6ff051285b6dc73da7f41e68e26093ede7f/docs/checks/01-02-mbse-semantic-correction-acceptance-2026-12-11.md), [полный комплект 02](https://github.com/andreybashun/Canon/tree/a97427240b86bf273becc79eb1f74c18d9a74858/docs/interfaces/mbse/v0.1/), [передача S-01–03](https://github.com/andreybashun/Canon/blob/a97427240b86bf273becc79eb1f74c18d9a74858/docs/02-MBSE-SEMANTIC-HANDOFF.md). BASE B-7, режим 1 — представление доказательной структуры, не генерация математической модели/теоремы.

## 1. Идентичность, исполнение, фактические результаты

Прочитан полный комплект: 9 файлов, шесть исходных ссылок реестра по закреплённым commit/path, четыре отдельных source pins. В предыдущем независимом вызове рассчитан Git blob SHA-1 точных UTF-8 байтов с заголовком Git blob: **9/9, 6/6, 4/4 совпали**. Нормализации не потребовалось. Источники context/intervention совпадают между реестром и pins, SysML/KerML совпадают с закреплёнными языковыми файлами. Материалы импортированы read-only в память среды исполнения, без редактирования или подмены исходных схем. Манифест ниже. Дельта 02 от ee433dfa5dfd1b72de60a4654844b1e39edf8fce — пять файлов; языковые файлы не изменены.

| Проверка | Фактический результат 06 |
|---|---|
| control.mjs | 15/15 PASS; полное совпадение массива результатов с checks.json |
| semantic-control.mjs | 38/38 PASS: BASE 1, S-01 9, S-02 13, S-03 15; полное совпадение массива с semantic-checks.json |
| Дополнительная независимая сверка конкретного экземпляра | 16/16 PASS; не складывать как независимую полноту покрытия |

Фактическое исполнение: независимая ECMAScript-среда коннектора, точные тела функций `contentCheck/controls` и `validate/controls` из закреплённых .mjs до файлового CLI-входа; переданы проверенные исходные тексты и JSON. Хеши проверены отдельно, а не сняты ради запуска. Повторён непосредственно перед записью карточки, массивы результатов ниже. Native Node CLI **не выполнен**: в контейнере `node --version` дал v22.16.0, `git ls-remote https://github.com/andreybashun/Canon.git refs/heads/architecture/interfaces` завершился `Could not resolve host: github.com`; отдельное получение raw-файла недоступно. Точный полный комплект не материализован в файловой среде Node; никаких фиктивных exit codes или stdout Node. Это ограничение приёмки, а не результат отрицательной проверки самих моделей.

## 2. Прослеживаемость и S-01–03

Независимо сверены 31 уникальный ID, исходные указатели и ссылки на свидетельства, 12 дословных требований с владельцами (R1–R6/H-R1–H-R6), восемь PO/HIST и карта зависимостей, исходные G1–G4, существование используемых ID в матрице из 18 портовых строк, восемь пар кандидатной проекции. OPEN сохранены. Проверка имён — текстовая, не компиляторное разрешение.

- S-01: D1/D2 — семейство D, C1 — актуальное состояние C. I1 связывает оба результата, G0 — референсный материальный датум, G1 — актуальная геометрия; четыре экземплярных записи, pointers, версии, componentId/datumId, identity/spatial и два времени сверены по fixture. actualContext/actualReturn — исходный qAdmit 03-PIT-COMPLETION-01 v0.1, не тестовая находка. Реальные UNKNOWN не заполнены. Внешняя карта фиксирует соответствия, не выполняет присваивание ref/feature в языке.
- S-02: девять утверждений, четыре источника, spatial paths 0,1. Три среза независимо вычислены из необходимых прямых ссылок, позднее знание не переписывает раннее; поздний/отсутствующий/неизвестный прямой источник блокирует зависимую запись, а не независимое событие. Общий транзитивный as-of и доверенный журнал не доказаны.
- S-03: quantity.guarantee=none, assessment.guarantee=synthetic arithmetic only; sufficient(D1,D2,C1)=(null,true,true) только в заданной игрушечной области, joint_sufficient=null. Repeat/residual UNKNOWN; E2 — установленный дефицит свидетельств, гарантия Q UNKNOWN, не доказанная невозможность допуска. Регистрация — только input; Q_hist и Q_admit/G1–G4 раздельны и не исполнены. ENGINEER_CONTEXT, RETURN_READY=false, authorization=false. Допуск/ремонт не присваиваются.

| tick | D | C / I | Источники | before / corrosion |
|---|---|---|---|---|
| 0 | D1 UNKNOWN | — | O0 | UNKNOWN |
| 1 | D1 UNKNOWN | C1=(700,1000) мкм, I1 | O0, E-op, E-post | UNKNOWN; after/removal доступны |
| 2 | D2=(200,0) мкм, D1 сохранена | C1 и I1 сохранены | + E-pre | (800,1000) / (200,0) мкм |

E-pre — общий источник D2/before/corrosion; E-post — общий источник C1/after. Сверен баланс 1000−200−100=700 мкм без двойного учёта. Только синтетическая арифметика. Прежние контракты и темпоральные метрики не меняются.

## 3. Воспроизведённые пределы проверки

На незакреплённых копиях выполнены два конкретных отрицательных диагностических эксперимента:

1. `projection[4].sysml="NoSuchPackage::D1"`: contentCheck и semantic validate дали errors=[]; первый сравнивает конечный сегмент имени, второй не проверяет projection. Полное имя пространства имён не проверяется. В исходной карте соответствие правильное; закреплённый SHA traceability обнаружил бы подмену.
2. `actualReturn.originalRequest="FOREIGN-Q"` в копии SysML: contentCheck дал errors=[]; тело semantic validate не читает текст языка. Неизменный language pin отклонил бы изменённые байты; это защита идентичности, не доказательство семантики произвольной новой модели. В оригинале ID независимо сверены и совпадают.

Это дефицит общей проверки, не ошибка закреплённого экземпляра. Повторный вход для расширения области: 02/05/06 предъявляют проверку полных имён и фактических ref/feature связей с исходными источниками и негативные тесты; 01 принимает объявленный класс. Общий транслятор не разрабатывается.

## 4. Языковой gate отдельно

Прежний pc-checks.json — транскрипция сообщений владельца, не собственное исполнение 06. VS Code elan8.spec42@0.65.0: заявлены отсутствие Problems и 4/4 отрицательных контроля (незакрытая скобка SysML, String/Integer SysML, UnknownType KerML и SysML). Git target 336ad56430d623ab356150c4643078b52207281d проверен: два language blob совпадают с нынешними. Однако локальные HEAD/чистота/байты ПК не подтверждены; server build/standard library revision неизвестны; CLI не сообщён. Ранее сообщённые Node v20.9.0 15/15 — те же контентные тесты, не языковой parser.

В доступном контейнере command -v spec42/code/sysml не обнаружил инструмента, поиск spec42/sysml/kerml в доступных каталогах /opt, /usr/local/bin, /home/oai, /tmp и /mnt/data совместимого checker не выявил. **Language validation BLOCKED_ENVIRONMENT.** Независимая диагностика обоих языковых файлов, типизация, разрешение ссылок, полная конформность, библиотеки, квалификация OPEN. Node и regex не заменяют языковую проверку.

Владельцы: 02 — языковая модель и среда, 06 — независимая проверка, 01 — приёмка. Критерий повторного входа: совместимый checker, версии tool/server/library, проверенные локальные Git blob SHA обеих моделей, сохранённые диагностики обоих файлов и отрицательных контролей синтаксиса/типизации/ссылок, фактические exit codes и область поддержки. Native Node CLI — доступ точных файлов закреплённого checkout, stdout/exit/source binding. Не назначать домашнее окно ради закрытия этого дефицита.

## 5. OPEN, сохранность, остановка

Сохранены PO-OBS/TRAJ/JOINT/RETURN, HIST-ANCHOR/TRANSFER/JOINT/RECORD и прежние владельцы/критерии; атомарный G4, общий as-of/журнал/трансформации, COMP/C0/SSAbstractPilot, формальный контракт, M1/M2/M3/M4/полные M5/M6, механическая оболочка, шов формы, реактивация, H_HORIZON и физическая достижимость OPEN. Режим 2/мост KerML–Lean, API, общий транслятор, общая языковая/семантическая конформность и квалификация OPEN. Вертикальная композиция и T3/E_V — отдельное решение 01. S1/S3/C2/C3, M5-S3, ENGINEER_CONTEXT, intervention и два завершённых исследовательских цикла неизменны. Lean, физические исследования, вертикальная композиция, прежние регрессии не запускались; расчётные домашние окна 2/5 без нового расхода.

**Получатель 01:** принять ограниченный результат представления и внешней карты либо указать конкретный дефицит. Native CLI и языковой gate не закрывать. 06 останавливает текущий контроль на карточке; следующий проход только по новому основанию/решению 01.

## 6. Команды воспроизведения (не заявление об исполнении Node CLI)

В неизменённом checkout 02 `a97427240b86bf273becc79eb1f74c18d9a74858`, из корня:
```sh
git rev-parse HEAD
git status --short
git hash-object docs/interfaces/mbse/v0.1/CanonMBSE.sysml
git hash-object docs/interfaces/mbse/v0.1/CanonKernel.kerml
git hash-object docs/interfaces/mbse/v0.1/traceability.json
node --version
node docs/interfaces/mbse/v0.1/control.mjs .
node docs/interfaces/mbse/v0.1/semantic-control.mjs .
```
Сверить все source pins/источники по манифесту, не менять пути или байты.

<details><summary>Receipt: исходные SHA, фактическая среда, проверка и ограничения</summary>

```json
{
  "task": "01->06 independent MBSE mode 1 audit",
  "source_01": "4f04a6ff051285b6dc73da7f41e68e26093ede7f",
  "source_02": "a97427240b86bf273becc79eb1f74c18d9a74858",
  "base_06": "a18fae7c8e5043ba8a0af2fe6aa9251afc47933b",
  "status": "PRESENTED_FOR_01_ACCEPTANCE_CONTENT_PASS_NATIVE_CLI_AND_LANGUAGE_OPEN",
  "hash_verification": {
    "algorithm": "Git SHA-1 of UTF-8 bytes with blob header; independently computed in earlier connector execution, all match, no normalization",
    "package": {
      "CanonKernel.kerml": "caaebd81ef997388ba1e8175b88c752b55ec6036",
      "CanonMBSE.sysml": "efb177950c05712ba6a8e9f8418075fbd87a1b0a",
      "README.md": "fdf191cb065b7ad6df56284c8de547a85cc13e73",
      "checks.json": "e70d49d46a1d7495fb1e57ea85da8d8bd5a5499e",
      "control.mjs": "61b5f503ee58f66a2b00d9f61858af5344062a34",
      "pc-checks.json": "7b72631bd42318b3e07985e1b2b66771b120e6d7",
      "semantic-checks.json": "13d55257c5ac66a30290e0ac241816f0c9587230",
      "semantic-control.mjs": "e446a96fdab1f83dc56ff71174284d6004a3343c",
      "traceability.json": "634de64176de8a538d5302f8095ff1a74f3b69b5"
    },
    "package_pass": "9/9",
    "sources": {
      "context": {
        "commit": "90eeed4423adde3bbe323c041dd220e6ae54e221",
        "path": "docs/interfaces/engineer-context/v0.1/context.json",
        "blob_sha": "da34cff18981dc5102cd2ee36c90bacefb02762c"
      },
      "intervention": {
        "commit": "f82b1210bdbccd0ee227e0426697b8adad7d5387",
        "path": "docs/interfaces/intervention/v0.1/fixture.json",
        "blob_sha": "8bba07f836f1766faf61535a16ccea296233bdff"
      },
      "matrix": {
        "commit": "f82b1210bdbccd0ee227e0426697b8adad7d5387",
        "path": "docs/interfaces/v0.1/matrix.json",
        "blob_sha": "15d462edefd8ee1ddb05bf0b54723698819db6e2"
      },
      "decision": {
        "commit": "d6d894bf063eaf67ab4e7fe7550d97d624ece92d",
        "path": "docs/checks/01-mbse-layer-decision-2026-12-10.md",
        "blob_sha": "adaeaa8900e4531d7688ececbac9ffc659b61833"
      },
      "ec06": {
        "commit": "49e0e12cfcc5096ea7012138671b334dbd703aa6",
        "path": "docs/06-ENGINEER-CONTEXT-HANDOFF.md",
        "blob_sha": "feca5659f2255adfd5e581e96ea0c6e17c97edd9"
      },
      "temporal06": {
        "commit": "a18fae7c8e5043ba8a0af2fe6aa9251afc47933b",
        "path": "docs/06-TEMPORAL-COMPOSITION-HANDOFF.md",
        "blob_sha": "6ac2276ef407bce66227b0102833ad0261c9914e"
      }
    },
    "source_pass": "6/6",
    "pins": {
      "context": {
        "path": "docs/interfaces/engineer-context/v0.1/context.json",
        "commit": "ee433dfa5dfd1b72de60a4654844b1e39edf8fce",
        "blob_sha": "da34cff18981dc5102cd2ee36c90bacefb02762c"
      },
      "intervention": {
        "path": "docs/interfaces/intervention/v0.1/fixture.json",
        "commit": "ee433dfa5dfd1b72de60a4654844b1e39edf8fce",
        "blob_sha": "8bba07f836f1766faf61535a16ccea296233bdff"
      },
      "sysml": {
        "path": "docs/interfaces/mbse/v0.1/CanonMBSE.sysml",
        "commit": "ee433dfa5dfd1b72de60a4654844b1e39edf8fce",
        "blob_sha": "efb177950c05712ba6a8e9f8418075fbd87a1b0a"
      },
      "kerml": {
        "path": "docs/interfaces/mbse/v0.1/CanonKernel.kerml",
        "commit": "ee433dfa5dfd1b72de60a4654844b1e39edf8fce",
        "blob_sha": "caaebd81ef997388ba1e8175b88c752b55ec6036"
      }
    },
    "pin_pass": "4/4"
  },
  "execution": {
    "environment": "independent ECMAScript connector runtime; exact function bodies extracted from pinned .mjs sources, supplied exact input text/JSON; hash verification separate; not Node CLI",
    "control": {
      "passed": 15,
      "total": 15,
      "exact_author_test_array_match": true
    },
    "semantic_control": {
      "passed": 38,
      "total": 38,
      "groups": {
        "BASE": 1,
        "S-01": 9,
        "S-02": 13,
        "S-03": 15
      },
      "exact_author_test_array_match": true
    },
    "additional_independent_content_checks": {
      "passed": 16,
      "total": 16,
      "checks": [
        "31 unique trace rows",
        "all trace source/pointers and evidence references",
        "twelve full requirements and owners",
        "all eight obligations open and provenance preserved",
        "G1-G4 text and gate distinction",
        "all matrix port references",
        "8 candidate projections; names and local lexical roles",
        "S01 four exact external instances",
        "S01 family and geometry roles",
        "S01 actual query binding and unknown fields",
        "S02 four evidence refs",
        "S02 nine explicit direct claims",
        "S02 independent direct knowledge cuts",
        "spatial order and separate loss ledger",
        "S03 quantity versus assessment guarantees",
        "S03 UNKNOWN, evidence deficit and no authorization"
      ]
    },
    "native_node": {
      "version_available": "v22.16.0",
      "status": "NOT_RUN",
      "exit_codes": null,
      "blocker": "Git DNS failed; raw retrieval/download unavailable; full exact package not materialized in Node filesystem"
    }
  },
  "cuts": [
    {
      "tick": 0,
      "D": "D1",
      "C": null,
      "I": null,
      "available": [
        "D1"
      ],
      "evidence_ids": [
        "O0"
      ],
      "pre": null,
      "corrosion": null,
      "removal": null,
      "after": null,
      "D_quantity_status": "unknown"
    },
    {
      "tick": 1,
      "D": "D1",
      "C": "C1",
      "I": "I1",
      "available": [
        "C1",
        "D1",
        "I1",
        "after",
        "operation",
        "removal"
      ],
      "evidence_ids": [
        "E-op",
        "E-post",
        "O0"
      ],
      "pre": null,
      "corrosion": null,
      "removal": [
        100,
        0
      ],
      "after": [
        700,
        1000
      ],
      "D_quantity_status": "unknown"
    },
    {
      "tick": 2,
      "D": "D2",
      "C": "C1",
      "I": "I1",
      "available": [
        "C1",
        "D1",
        "D2",
        "I1",
        "after",
        "before",
        "corrosion",
        "operation",
        "removal"
      ],
      "evidence_ids": [
        "E-op",
        "E-post",
        "E-pre",
        "O0"
      ],
      "pre": [
        800,
        1000
      ],
      "corrosion": [
        200,
        0
      ],
      "removal": [
        100,
        0
      ],
      "after": [
        700,
        1000
      ],
      "D_quantity_status": "assumed"
    }
  ],
  "limits": {
    "wrong_namespace_copy": {
      "content_errors": [],
      "semantic_errors": []
    },
    "wrong_request_sysml_copy": {
      "content_errors": []
    },
    "language": "BLOCKED_ENVIRONMENT",
    "prior_gui": "reported fragment only; local bytes/server/library unbound",
    "general_conformance": "OPEN",
    "qualification": "OPEN"
  },
  "new_home_windows": 0,
  "new_lean_runs": 0,
  "new_solves": 0,
  "vertical_composition": false
}
```

</details>

<details><summary>Фактический результат повторного исполнения 15 проверок (ECMAScript, не CLI stdout)</summary>

```json
{
  "passed": 15,
  "total": 15,
  "tests": [
    {
      "name": "baseline source/trace/representation",
      "pass": true,
      "errors": []
    },
    {
      "name": "missing R trace",
      "pass": true,
      "errors": [
        "trace coverage"
      ]
    },
    {
      "name": "wrong model version",
      "pass": true,
      "errors": [
        "trace fields R1"
      ]
    },
    {
      "name": "missing typed target",
      "pass": true,
      "errors": [
        "trace reference R1"
      ]
    },
    {
      "name": "wrong port",
      "pass": true,
      "errors": [
        "trace reference R1"
      ]
    },
    {
      "name": "swap D/C SysML",
      "pass": true,
      "errors": [
        "D/I/C reference roles"
      ]
    },
    {
      "name": "swap D/C KerML",
      "pass": true,
      "errors": [
        "D/I/C reference roles"
      ]
    },
    {
      "name": "wrong port conjugation",
      "pass": true,
      "errors": [
        "port/direction"
      ]
    },
    {
      "name": "drop UNKNOWN",
      "pass": true,
      "errors": [
        "unknown D1"
      ]
    },
    {
      "name": "late evidence moved to early model",
      "pass": true,
      "errors": [
        "time mapping D2"
      ]
    },
    {
      "name": "late data in early slice",
      "pass": true,
      "errors": [
        "as-of slices"
      ]
    },
    {
      "name": "false repair",
      "pass": true,
      "errors": [
        "context boundary"
      ]
    },
    {
      "name": "close open PO",
      "pass": true,
      "errors": [
        "PO/HIST promotion PO-JOINT"
      ]
    },
    {
      "name": "double loss",
      "pass": true,
      "errors": [
        "loss ledger"
      ]
    },
    {
      "name": "merge gates",
      "pass": true,
      "errors": [
        "gate separation"
      ]
    }
  ]
}
```

</details>

<details><summary>Фактический результат повторного исполнения 38 проверок (ECMAScript, не CLI stdout)</summary>

```json
{
  "passed": 38,
  "total": 38,
  "tests": [
    {
      "id": "BASE",
      "name": "fixed source/instance/claim/guarantee map",
      "expected": "valid",
      "pass": true,
      "errors": []
    },
    {
      "id": "S-01",
      "name": "I1 damage substituted with C1",
      "expected": "S-01 instance",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding",
        "S-02 finite cuts agree with source and registry",
        "S-02 no future knowledge and independent event registration"
      ]
    },
    {
      "id": "S-01",
      "name": "wrong current-model target",
      "expected": "S-01 instance",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding"
      ]
    },
    {
      "id": "S-01",
      "name": "foreign component in instance",
      "expected": "S-01 instance",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding"
      ]
    },
    {
      "id": "S-01",
      "name": "foreign material datum",
      "expected": "S-01 instance",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding"
      ]
    },
    {
      "id": "S-01",
      "name": "G1 substituted for material G0",
      "expected": "S-01 instance",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding"
      ]
    },
    {
      "id": "S-01",
      "name": "wrong revision",
      "expected": "S-01 instance",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding",
        "S-01 common identity, family and revision consistency"
      ]
    },
    {
      "id": "S-01",
      "name": "wrong original request revision",
      "expected": "S-01 instance",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding"
      ]
    },
    {
      "id": "S-01",
      "name": "actualContext bound to foreign request",
      "expected": "S-01 instance",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding"
      ]
    },
    {
      "id": "S-01",
      "name": "synthetic ID promoted to real context",
      "expected": "S-01 no synthetic",
      "pass": true,
      "errors": [
        "S-01 instance/identity/datum/request binding",
        "S-01 no synthetic actual identity or horizon"
      ]
    },
    {
      "id": "S-02",
      "name": "D1 observation omitted",
      "expected": "S-02 source",
      "pass": true,
      "errors": [
        "S-02 source/time/spatial claim binding",
        "S-02 finite cuts agree with source and registry",
        "S-02 no future knowledge and independent event registration"
      ]
    },
    {
      "id": "S-02",
      "name": "before substituted with E-op",
      "expected": "S-02 source",
      "pass": true,
      "errors": [
        "S-02 source/time/spatial claim binding",
        "S-02 finite cuts agree with source and registry",
        "S-02 no future knowledge and independent event registration"
      ]
    },
    {
      "id": "S-02",
      "name": "D2 selected in tick 1",
      "expected": "S-02 finite",
      "pass": true,
      "errors": [
        "S-02 finite cuts agree with source and registry"
      ]
    },
    {
      "id": "S-02",
      "name": "source times mixed",
      "expected": "S-02 source",
      "pass": true,
      "errors": [
        "S-02 source/time/spatial claim binding",
        "S-02 finite cuts agree with source and registry",
        "S-02 no future knowledge and independent event registration"
      ]
    },
    {
      "id": "S-02",
      "name": "spatial indices reversed",
      "expected": "S-02 source",
      "pass": true,
      "errors": [
        "S-02 source/time/spatial claim binding"
      ]
    },
    {
      "id": "S-02",
      "name": "shared E-pre counted twice",
      "expected": "S-02 finite",
      "pass": true,
      "errors": [
        "S-02 finite cuts agree with source and registry"
      ]
    },
    {
      "id": "S-02",
      "name": "old revision erased from history",
      "expected": "S-02 source",
      "pass": true,
      "errors": [
        "S-02 source/time/spatial claim binding",
        "S-02 no duplicate sources or lost revision"
      ]
    },
    {
      "id": "S-02",
      "name": "late E-pre blocks D2/before/corrosion, not I1",
      "pass": true,
      "cut2": {
        "tick": 2,
        "D": "D1",
        "C": "C1",
        "I": "I1",
        "available": [
          "C1",
          "D1",
          "I1",
          "after",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-post",
          "O0"
        ],
        "pre": null,
        "corrosion": null,
        "removal": [
          100,
          0
        ],
        "after": [
          700,
          1000
        ],
        "D_quantity_status": "unknown"
      },
      "cut1": {
        "tick": 1,
        "D": "D1",
        "C": "C1",
        "I": "I1",
        "available": [
          "C1",
          "D1",
          "I1",
          "after",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-post",
          "O0"
        ],
        "pre": null,
        "corrosion": null,
        "removal": [
          100,
          0
        ],
        "after": [
          700,
          1000
        ],
        "D_quantity_status": "unknown"
      }
    },
    {
      "id": "S-02",
      "name": "missing E-pre blocks D2/before/corrosion, not I1",
      "pass": true,
      "cut2": {
        "tick": 2,
        "D": "D1",
        "C": "C1",
        "I": "I1",
        "available": [
          "C1",
          "D1",
          "I1",
          "after",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-post",
          "O0"
        ],
        "pre": null,
        "corrosion": null,
        "removal": [
          100,
          0
        ],
        "after": [
          700,
          1000
        ],
        "D_quantity_status": "unknown"
      },
      "cut1": {
        "tick": 1,
        "D": "D1",
        "C": "C1",
        "I": "I1",
        "available": [
          "C1",
          "D1",
          "I1",
          "after",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-post",
          "O0"
        ],
        "pre": null,
        "corrosion": null,
        "removal": [
          100,
          0
        ],
        "after": [
          700,
          1000
        ],
        "D_quantity_status": "unknown"
      }
    },
    {
      "id": "S-02",
      "name": "unknown E-pre time blocks D2/before/corrosion, not I1",
      "pass": true,
      "cut2": {
        "tick": 2,
        "D": "D1",
        "C": "C1",
        "I": "I1",
        "available": [
          "C1",
          "D1",
          "I1",
          "after",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-post",
          "O0"
        ],
        "pre": null,
        "corrosion": null,
        "removal": [
          100,
          0
        ],
        "after": [
          700,
          1000
        ],
        "D_quantity_status": "unknown"
      },
      "cut1": {
        "tick": 1,
        "D": "D1",
        "C": "C1",
        "I": "I1",
        "available": [
          "C1",
          "D1",
          "I1",
          "after",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-post",
          "O0"
        ],
        "pre": null,
        "corrosion": null,
        "removal": [
          100,
          0
        ],
        "after": [
          700,
          1000
        ],
        "D_quantity_status": "unknown"
      }
    },
    {
      "id": "S-02",
      "name": "missing E-post blocks C1/after, not I1",
      "pass": true,
      "cut2": {
        "tick": 2,
        "D": "D2",
        "C": null,
        "I": "I1",
        "available": [
          "D1",
          "D2",
          "I1",
          "before",
          "corrosion",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-pre",
          "O0"
        ],
        "pre": [
          800,
          1000
        ],
        "corrosion": [
          200,
          0
        ],
        "removal": [
          100,
          0
        ],
        "after": null,
        "D_quantity_status": "assumed"
      },
      "cut1": {
        "tick": 1,
        "D": "D1",
        "C": null,
        "I": "I1",
        "available": [
          "D1",
          "I1",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "O0"
        ],
        "pre": null,
        "corrosion": null,
        "removal": [
          100,
          0
        ],
        "after": null,
        "D_quantity_status": "unknown"
      }
    },
    {
      "id": "S-02",
      "name": "missing E-op blocks I1/operation/removal independently",
      "pass": true,
      "cut2": {
        "tick": 2,
        "D": "D2",
        "C": "C1",
        "I": null,
        "available": [
          "C1",
          "D1",
          "D2",
          "after",
          "before",
          "corrosion"
        ],
        "evidence_ids": [
          "E-post",
          "E-pre",
          "O0"
        ],
        "pre": [
          800,
          1000
        ],
        "corrosion": [
          200,
          0
        ],
        "removal": null,
        "after": [
          700,
          1000
        ],
        "D_quantity_status": "assumed"
      },
      "cut1": {
        "tick": 1,
        "D": "D1",
        "C": "C1",
        "I": null,
        "available": [
          "C1",
          "D1",
          "after"
        ],
        "evidence_ids": [
          "E-post",
          "O0"
        ],
        "pre": null,
        "corrosion": null,
        "removal": null,
        "after": [
          700,
          1000
        ],
        "D_quantity_status": "unknown"
      }
    },
    {
      "id": "S-02",
      "name": "missing O0 blocks D1 and D2, not independent event",
      "pass": true,
      "cut2": {
        "tick": 2,
        "D": null,
        "C": "C1",
        "I": "I1",
        "available": [
          "C1",
          "I1",
          "after",
          "before",
          "corrosion",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-post",
          "E-pre"
        ],
        "pre": [
          800,
          1000
        ],
        "corrosion": [
          200,
          0
        ],
        "removal": [
          100,
          0
        ],
        "after": [
          700,
          1000
        ],
        "D_quantity_status": null
      },
      "cut1": {
        "tick": 1,
        "D": null,
        "C": "C1",
        "I": "I1",
        "available": [
          "C1",
          "I1",
          "after",
          "operation",
          "removal"
        ],
        "evidence_ids": [
          "E-op",
          "E-post"
        ],
        "pre": null,
        "corrosion": null,
        "removal": [
          100,
          0
        ],
        "after": [
          700,
          1000
        ],
        "D_quantity_status": null
      }
    },
    {
      "id": "S-03",
      "name": "synthetic assessment promoted to quantity guarantee",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "D1 sufficient despite UNKNOWN",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "joint sufficient from independent checks",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "repeat unknown replaced by false",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "residual damage unknown replaced by zero",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "E2 deficit downgraded to unknown",
      "expected": "S-03 E2",
      "pass": true,
      "errors": [
        "S-03 E2 fact distinct from guarantee"
      ]
    },
    {
      "id": "S-03",
      "name": "E2 establishes physical impossibility",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "R6 dependency lost",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "PO falsely closed",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "HIST falsely closed",
      "expected": "S-03 obligation",
      "pass": true,
      "errors": [
        "S-03 obligation open HIST-RECORD"
      ]
    },
    {
      "id": "S-03",
      "name": "registration used as gate",
      "expected": "S-03 distinct",
      "pass": true,
      "errors": [
        "S-03 distinct gate/input semantics"
      ]
    },
    {
      "id": "S-03",
      "name": "registration requires RETURN_READY",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "historical gate replaced by G1-G4",
      "expected": "S-03 guarantee",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding"
      ]
    },
    {
      "id": "S-03",
      "name": "automatic repair",
      "expected": "S-03 no automatic",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding",
        "S-03 no automatic outcome or return"
      ]
    },
    {
      "id": "S-03",
      "name": "automatic admission",
      "expected": "S-03 no automatic",
      "pass": true,
      "errors": [
        "S-03 guarantee/UNKNOWN/gate/obligation binding",
        "S-03 no automatic outcome or return"
      ]
    }
  ]
}
```

</details>
