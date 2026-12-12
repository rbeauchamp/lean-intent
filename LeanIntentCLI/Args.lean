module

public import LeanIntent.Confirmation
public import LeanIntent.Required.ModuleName

public section

namespace LeanIntentCLI

open LeanIntent

@[expose] def cliVersion : String := "0.7.0"

@[expose] def defaultToolchain : String := "leanprover/lean4:v4.36.0"

structure InitOpts where
  isolated : Bool := false
  dir? : Option String := none
  specLib : String := "Specification"
  project : Ident := Word.of "my-project"
  ownersLog? : Option Ident := none
  rev : String := "v" ++ cliVersion
  force : Bool := false
  deriving @[expose] DecidableEq

structure CheckOpts where
  dir : String := "."
  libs : List Lean.Name := []
  parent? : Option String := none
  excludeModules : List Lean.Name := []
  excludeDecls : List Lean.Name := []
  strict : Bool := false
  noAwaiting : Bool := false
  requireConfirmation : Bool := false
  exempt : List Lean.Name := []
  deriving @[expose] DecidableEq, Repr

structure RenderOpts where
  dir : String := "."
  decl : Lean.Name
  libs : List Lean.Name := []
  modules : List Lean.Name := []
  exact : Bool := false
  checked : Bool := false
  deriving @[expose] DecidableEq, Repr

structure AnswerOpts where
  dir : String := "."
  deliverable : Lean.Name
  question : Confirmation.Asked
  project : Ident
  id : Ident
  date : Date
  source : Source
  principal : Ident
  delegation? : Option Ident := none
  verdict : Verdict
  libs : List Lean.Name := []
  modules : List Lean.Name := []
  deriving @[expose] DecidableEq

inductive Command where
  | help
  | version
  | init (opts : InitOpts)
  | check (opts : CheckOpts)
  | render (opts : RenderOpts)
  | answer (opts : AnswerOpts)
  | workerExecutable
  deriving @[expose] DecidableEq

@[expose] def usageText : String :=
  String.intercalate "\n"
    [ s!"lean-intent {cliVersion} — turnkey CLI for rbeauchamp/lean-intent"
    , ""
    , "Usage:"
    , "  lean-intent init [--isolated] [--with-owners-log] [--dir <path>] [--spec-lib <Lib>] [--project <id>] [--owner <id>] [--rev <tag>] [--force]"
    , "  lean-intent check [--dir <path>] [--lib <Lib>...] [--parent <path>] [--exclude-module <Mod>...] [--exclude-decl <Decl>...] [--strict] [--no-awaiting] [--require-confirmation] [--exempt <Exe>...]"
    , "  lean-intent render <Decl> [--dir <path>] [--lib <Lib>...] [--module <Mod>...] [--exact] [--checked]"
    , "  lean-intent answer --deliverable <Decl> --target <restatement|consequence:NAME> --project <id> --id <id> --date <YYYY-MM-DD> (--words <text> | --ref <location>) --by <principal> [--delegation <id>] --verdict <confirmed|declined> [--dir <path>] [--lib <Lib>...] [--module <Mod>...]"
    , "  lean-intent --version | --help"
    ]

@[expose] def parseIdent (label raw : String) : Except String Ident :=
  if h1 : raw.toList = [] then
    .error s!"invalid {label}: must not be empty"
  else if h2 : raw.toList.all identChar = true then
    .ok ⟨raw, ⟨h1, h2⟩⟩
  else
    .error s!"invalid {label} {raw.quote}: allowed characters are ASCII letters, digits, ., _, -, @, +, /"

theorem parseIdent_toString {label raw : String} {id : Ident} (h : parseIdent label raw = .ok id) :
    id.toString = raw := by
  unfold parseIdent at h
  split at h
  · cases h
  · split at h
    · cases h
      rfl
    · cases h

@[expose] def parseNatExact (raw : String) (expectedLen : Nat) : Option Nat :=
  if raw.length == expectedLen && raw.all fun c => '0' ≤ c && c ≤ '9' then
    raw.toNat?
  else
    none

@[expose] def parseDate (raw : String) : Except String Date :=
  match raw.splitOn "-" with
  | [ys, ms, ds] =>
    match parseNatExact ys 4, parseNatExact ms 2, parseNatExact ds 2 with
    | some y, some m, some d =>
      if h : Date.isValid y m d = true then
        .ok ⟨y, m, d, h⟩
      else
        .error s!"invalid date {raw.quote}: out of calendar range"
    | _, _, _ =>
      .error s!"invalid date {raw.quote}: expected YYYY-MM-DD"
  | _ => .error s!"invalid date {raw.quote}: expected YYYY-MM-DD"

theorem parseDate_valid {raw : String} {d : Date} (_ : parseDate raw = .ok d) :
    Date.isValid d.year d.month d.day = true :=
  d.valid

@[expose] def parseVerdict (raw : String) : Except String Verdict :=
  match raw with
  | "confirmed" => .ok .confirmed
  | "declined" => .ok .declined
  | _ => .error s!"invalid --verdict {raw.quote}: expected 'confirmed' or 'declined'"

@[expose] def parseAsked (raw : String) : Except String Confirmation.Asked :=
  if raw == "restatement" then
    .ok .restatement
  else if raw.startsWith "consequence:" then
    let name := (raw.drop "consequence:".length).toString
    if name.trimAscii.isEmpty then
      .error "invalid --target: consequence name after 'consequence:' must not be blank"
    else
      .ok (.consequence name)
  else
    .error s!"invalid --target {raw.quote}: expected 'restatement' or 'consequence:<name>'"

@[expose] def parseDottedName (label raw : String) : Except String Lean.Name :=
  if raw.isEmpty then
    .error s!"invalid {label}: must not be empty"
  else
    let parts := raw.splitOn "."
    if parts.any (·.isEmpty) then
      .error s!"invalid {label} {raw.quote}: empty segment in dotted name"
    else
      .ok (parts.foldl (fun acc seg => Lean.Name.str acc seg) .anonymous)

@[expose] def parseExeName (raw : String) : Except String Lean.Name :=
  if raw.isEmpty then
    .error "invalid --exempt executable name: must not be empty"
  else if raw.contains '.' then
    parseDottedName "--exempt executable" raw
  else
    .ok (Lean.Name.mkSimple raw)

@[expose] def parseSpecLib (raw : String) : Except String String :=
  if Required.isPart raw.toList then
    .ok raw
  else
    .error s!"invalid --spec-lib {raw.quote}: expected a single Lean module segment starting with an ASCII letter (e.g. Specification)"

@[expose] def parseNonEmpty (label raw : String) : Except String String :=
  if raw.isEmpty then
    .error s!"invalid {label}: must not be empty"
  else
    .ok raw

@[expose] def shouldRunConfirmation (requireConfirmation : Bool) (ownersLogCount : Nat) : Bool :=
  requireConfirmation || ownersLogCount != 0

theorem shouldRunConfirmation_eq_true_iff (requireConfirmation : Bool) (ownersLogCount : Nat) :
    shouldRunConfirmation requireConfirmation ownersLogCount = true ↔
      requireConfirmation = true ∨ ownersLogCount ≠ 0 := by
  simp [shouldRunConfirmation]

theorem shouldRunConfirmation_eq_false_iff (requireConfirmation : Bool) (ownersLogCount : Nat) :
    shouldRunConfirmation requireConfirmation ownersLogCount = false ↔
      requireConfirmation = false ∧ ownersLogCount = 0 := by
  simp [shouldRunConfirmation]

structure InitBuilder where
  isolated : Bool := false
  withOwnersLog : Bool := false
  dir? : Option String := none
  specLib : String := "Specification"
  project : Ident := Word.of "my-project"
  owner? : Option Ident := none
  rev : String := "v" ++ cliVersion
  force : Bool := false

@[expose] def parseInitArgs (rest : List String) (b : InitBuilder := {}) : Except String InitOpts :=
  match rest with
  | [] =>
    if b.withOwnersLog then
      .ok {
        isolated := b.isolated
        dir? := b.dir?
        specLib := b.specLib
        project := b.project
        ownersLog? := some (b.owner?.getD (Word.of "owner"))
        rev := b.rev
        force := b.force
      }
    else if b.owner?.isSome then
      .error "--owner requires --with-owners-log"
    else
      .ok {
        isolated := b.isolated
        dir? := b.dir?
        specLib := b.specLib
        project := b.project
        ownersLog? := none
        rev := b.rev
        force := b.force
      }
  | "--isolated" :: tl => parseInitArgs tl { b with isolated := true }
  | "--with-owners-log" :: tl => parseInitArgs tl { b with withOwnersLog := true }
  | "--force" :: tl => parseInitArgs tl { b with force := true }
  | "--dir" :: v :: tl => do
    let d ← parseNonEmpty "--dir" v
    parseInitArgs tl { b with dir? := some d }
  | ["--dir"] => .error "missing value after --dir"
  | "--spec-lib" :: v :: tl => do
    let s ← parseSpecLib v
    parseInitArgs tl { b with specLib := s }
  | ["--spec-lib"] => .error "missing value after --spec-lib"
  | "--project" :: v :: tl => do
    let id ← parseIdent "--project" v
    parseInitArgs tl { b with project := id }
  | ["--project"] => .error "missing value after --project"
  | "--owner" :: v :: tl => do
    let id ← parseIdent "--owner" v
    parseInitArgs tl { b with owner? := some id }
  | ["--owner"] => .error "missing value after --owner"
  | "--rev" :: v :: tl => do
    let r ← parseNonEmpty "--rev" v
    parseInitArgs tl { b with rev := r }
  | ["--rev"] => .error "missing value after --rev"
  | arg :: _ => .error s!"unknown option for 'init': {arg.quote}"

theorem parseInitArgs_withOwnersLog_mono (rest : List String) (b : InitBuilder) {out : InitOpts}
    (h : parseInitArgs rest b = .ok out) (hw : b.withOwnersLog = true) :
    out.ownersLog?.isSome = true := by
  fun_induction parseInitArgs rest b <;> simp_all [bind, Except.bind]
  all_goals
    first
    | (subst h; rfl)
    | (split at h
       · cases h
       · solve_by_elim)

theorem parseInitArgs_withOwnersLog_cons (tl : List String) (b : InitBuilder) {out : InitOpts}
    (h : parseInitArgs ("--with-owners-log" :: tl) b = .ok out) :
    out.ownersLog?.isSome = true :=
  parseInitArgs_withOwnersLog_mono tl { b with withOwnersLog := true } h rfl

theorem parseInitArgs_default_noOwnersLog (rest : List String) (b : InitBuilder) {out : InitOpts}
    (h : parseInitArgs rest b = .ok out) (hw : b.withOwnersLog = false)
    (hnot : "--with-owners-log" ∉ rest) : out.ownersLog? = none := by
  fun_induction parseInitArgs rest b <;> simp_all [bind, Except.bind]
  all_goals
    first
    | (subst h; rfl)
    | (split at h
       · cases h
       · solve_by_elim)

theorem parseInitArgs_owner_requires_withOwnersLog (rest : List String) (b : InitBuilder)
    {out : InitOpts} (h : parseInitArgs rest b = .ok out)
    (hw : b.withOwnersLog = false) (ho : b.owner?.isSome = true)
    (hnot : "--with-owners-log" ∉ rest) : False := by
  fun_induction parseInitArgs rest b <;> simp_all [bind, Except.bind]
  all_goals
    split at h
    · cases h
    · solve_by_elim

theorem parseInitArgs_owner_preserved (rest : List String) (b : InitBuilder) {id : Ident}
    {out : InitOpts} (h : parseInitArgs rest b = .ok out) (ho : b.owner? = some id)
    (hnot : "--owner" ∉ rest) : out.ownersLog? = some id := by
  fun_induction parseInitArgs rest b <;> simp_all [bind, Except.bind]
  all_goals
    first
    | (subst h; rfl)
    | (split at h
       · cases h
       · solve_by_elim)

@[expose] def parseCheckArgs (rest : List String) (opts : CheckOpts := {}) : Except String CheckOpts :=
  match rest with
  | [] => .ok opts
  | "--strict" :: tl => parseCheckArgs tl { opts with strict := true }
  | "--no-awaiting" :: tl => parseCheckArgs tl { opts with noAwaiting := true }
  | "--require-confirmation" :: tl => parseCheckArgs tl { opts with requireConfirmation := true }
  | "--dir" :: v :: tl => do
    let d ← parseNonEmpty "--dir" v
    parseCheckArgs tl { opts with dir := d }
  | ["--dir"] => .error "missing value after --dir"
  | "--parent" :: v :: tl => do
    let p ← parseNonEmpty "--parent" v
    parseCheckArgs tl { opts with parent? := some p }
  | ["--parent"] => .error "missing value after --parent"
  | "--lib" :: v :: tl => do
    let n ← parseDottedName "--lib" v
    parseCheckArgs tl { opts with libs := opts.libs ++ [n] }
  | ["--lib"] => .error "missing value after --lib"
  | "--exclude-module" :: v :: tl => do
    let n ← parseDottedName "--exclude-module" v
    parseCheckArgs tl { opts with excludeModules := opts.excludeModules ++ [n] }
  | ["--exclude-module"] => .error "missing value after --exclude-module"
  | "--exclude-decl" :: v :: tl => do
    let n ← parseDottedName "--exclude-decl" v
    parseCheckArgs tl { opts with excludeDecls := opts.excludeDecls ++ [n] }
  | ["--exclude-decl"] => .error "missing value after --exclude-decl"
  | "--exempt" :: v :: tl => do
    let n ← parseExeName v
    parseCheckArgs tl { opts with exempt := opts.exempt ++ [n] }
  | ["--exempt"] => .error "missing value after --exempt"
  | arg :: _ => .error s!"unknown option for 'check': {arg.quote}"

theorem parseCheckArgs_requireConfirmation_mono (rest : List String) (opts : CheckOpts)
    {out : CheckOpts} (h : parseCheckArgs rest opts = .ok out)
    (hr : opts.requireConfirmation = true) : out.requireConfirmation = true := by
  fun_induction parseCheckArgs rest opts <;> simp_all [bind, Except.bind]
  all_goals
    split at h
    · cases h
    · solve_by_elim

theorem parseCheckArgs_requireConfirmation_cons (tl : List String) (opts : CheckOpts)
    {out : CheckOpts} (h : parseCheckArgs ("--require-confirmation" :: tl) opts = .ok out) :
    out.requireConfirmation = true :=
  parseCheckArgs_requireConfirmation_mono tl { opts with requireConfirmation := true } h rfl

theorem parseCheckArgs_requireConfirmation_default (rest : List String) (opts : CheckOpts)
    {out : CheckOpts} (h : parseCheckArgs rest opts = .ok out)
    (hr : opts.requireConfirmation = false) (hnot : "--require-confirmation" ∉ rest) :
    out.requireConfirmation = false := by
  fun_induction parseCheckArgs rest opts <;> simp_all [bind, Except.bind]
  all_goals
    split at h
    · cases h
    · solve_by_elim

structure RenderBuilder where
  dir : String := "."
  decl? : Option Lean.Name := none
  libs : List Lean.Name := []
  modules : List Lean.Name := []
  exact : Bool := false
  checked : Bool := false

@[expose] def parseRenderArgs (rest : List String) (b : RenderBuilder := {}) :
    Except String RenderOpts :=
  match rest with
  | [] =>
    match b.decl? with
    | some decl =>
      if b.exact && b.checked then
        .error "cannot combine --exact and --checked in 'render'"
      else
        .ok { dir := b.dir, decl, libs := b.libs, modules := b.modules, exact := b.exact, checked := b.checked }
    | none => .error "missing declaration name for 'render'"
  | "--exact" :: tl => parseRenderArgs tl { b with exact := true }
  | "--checked" :: tl => parseRenderArgs tl { b with checked := true }
  | "--dir" :: v :: tl => do
    let d ← parseNonEmpty "--dir" v
    parseRenderArgs tl { b with dir := d }
  | ["--dir"] => .error "missing value after --dir"
  | "--lib" :: v :: tl => do
    let n ← parseDottedName "--lib" v
    parseRenderArgs tl { b with libs := b.libs ++ [n] }
  | ["--lib"] => .error "missing value after --lib"
  | "--module" :: v :: tl => do
    let n ← parseDottedName "--module" v
    parseRenderArgs tl { b with modules := b.modules ++ [n] }
  | ["--module"] => .error "missing value after --module"
  | arg :: tl =>
    if arg.startsWith "-" then
      .error s!"unknown option for 'render': {arg.quote}"
    else if b.decl?.isSome then
      .error s!"unexpected extra positional argument for 'render': {arg.quote}"
    else do
      let n ← parseDottedName "declaration" arg
      parseRenderArgs tl { b with decl? := some n }

structure AnswerBuilder where
  dir : String := "."
  deliverable? : Option Lean.Name := none
  question? : Option Confirmation.Asked := none
  project? : Option Ident := none
  id? : Option Ident := none
  date? : Option Date := none
  source? : Option Source := none
  principal? : Option Ident := none
  delegation? : Option Ident := none
  verdict? : Option Verdict := none
  libs : List Lean.Name := []
  modules : List Lean.Name := []

@[expose] def parseAnswerArgs (rest : List String) (b : AnswerBuilder := {}) :
    Except String AnswerOpts :=
  match rest with
  | [] => do
    let some deliverable := b.deliverable? | .error "missing required --deliverable <Decl>"
    let some question := b.question? | .error "missing required --target <restatement|consequence:NAME>"
    let some project := b.project? | .error "missing required --project <id>"
    let some id := b.id? | .error "missing required --id <id>"
    let some date := b.date? | .error "missing required --date <YYYY-MM-DD>"
    let some source := b.source? | .error "missing required --words <text> or --ref <location>"
    let some principal := b.principal? | .error "missing required --by <principal>"
    let some verdict := b.verdict? | .error "missing required --verdict <confirmed|declined>"
    .ok {
      dir := b.dir, deliverable, question, project, id, date, source, principal,
      delegation? := b.delegation?, verdict, libs := b.libs, modules := b.modules
    }
  | "--dir" :: v :: tl => do
    let d ← parseNonEmpty "--dir" v
    parseAnswerArgs tl { b with dir := d }
  | ["--dir"] => .error "missing value after --dir"
  | "--deliverable" :: v :: tl => do
    let n ← parseDottedName "--deliverable" v
    parseAnswerArgs tl { b with deliverable? := some n }
  | ["--deliverable"] => .error "missing value after --deliverable"
  | "--target" :: v :: tl => do
    let q ← parseAsked v
    parseAnswerArgs tl { b with question? := some q }
  | ["--target"] => .error "missing value after --target"
  | "--project" :: v :: tl => do
    let p ← parseIdent "--project" v
    parseAnswerArgs tl { b with project? := some p }
  | ["--project"] => .error "missing value after --project"
  | "--id" :: v :: tl => do
    let i ← parseIdent "--id" v
    parseAnswerArgs tl { b with id? := some i }
  | ["--id"] => .error "missing value after --id"
  | "--date" :: v :: tl => do
    let d ← parseDate v
    parseAnswerArgs tl { b with date? := some d }
  | ["--date"] => .error "missing value after --date"
  | "--words" :: v :: tl =>
    if b.source?.isSome then
      .error "specify only one of --words or --ref"
    else if v.trimAscii.isEmpty then
      .error "invalid --words: must not be blank"
    else
      parseAnswerArgs tl { b with source? := some (.words v) }
  | ["--words"] => .error "missing value after --words"
  | "--ref" :: v :: tl =>
    if b.source?.isSome then
      .error "specify only one of --words or --ref"
    else if v.trimAscii.isEmpty then
      .error "invalid --ref: must not be blank"
    else
      parseAnswerArgs tl { b with source? := some (.reference v) }
  | ["--ref"] => .error "missing value after --ref"
  | "--by" :: v :: tl => do
    let p ← parseIdent "--by" v
    parseAnswerArgs tl { b with principal? := some p }
  | ["--by"] => .error "missing value after --by"
  | "--delegation" :: v :: tl => do
    let d ← parseIdent "--delegation" v
    parseAnswerArgs tl { b with delegation? := some d }
  | ["--delegation"] => .error "missing value after --delegation"
  | "--verdict" :: v :: tl => do
    let vd ← parseVerdict v
    parseAnswerArgs tl { b with verdict? := some vd }
  | ["--verdict"] => .error "missing value after --verdict"
  | "--lib" :: v :: tl => do
    let n ← parseDottedName "--lib" v
    parseAnswerArgs tl { b with libs := b.libs ++ [n] }
  | ["--lib"] => .error "missing value after --lib"
  | "--module" :: v :: tl => do
    let n ← parseDottedName "--module" v
    parseAnswerArgs tl { b with modules := b.modules ++ [n] }
  | ["--module"] => .error "missing value after --module"
  | arg :: _ => .error s!"unknown option for 'answer': {arg.quote}"

@[expose] def parseArgs : List String → Except String Command
  | [] | ["--help"] => .ok .help
  | ["--version"] => .ok .version
  | ["--internal-worker-executable"] => .ok .workerExecutable
  | "init" :: rest => Command.init <$> parseInitArgs rest
  | "check" :: rest => Command.check <$> parseCheckArgs rest
  | "render" :: rest => Command.render <$> parseRenderArgs rest
  | "answer" :: rest => Command.answer <$> parseAnswerArgs rest
  | cmd :: _ => .error s!"unknown command {cmd.quote}\n\n{usageText}"

end LeanIntentCLI
