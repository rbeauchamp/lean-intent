module

public import LeanIntentCLI.Args

public section

namespace LeanIntentCLI

@[expose] def renderToolchainFile : String :=
  defaultToolchain ++ "\n"

@[expose] def renderGitignoreFile : String :=
  "/.lake\n"

@[expose] def sanitizePackageName (project : String) : String :=
  let cleaned := String.ofList (project.toList.map fun c =>
    if ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_' then c
    else '_')
  if cleaned.isEmpty then "project_specification" else cleaned ++ "_specification"

@[expose] def renderIsolatedLakefile (project specLib rev : String)
    (parentPkg? : Option String) : String :=
  let pkgName := sanitizePackageName project
  let parentBlock := match parentPkg? with
    | some parentName =>
      String.intercalate "\n"
        [ ""
        , "[[require]]"
        , s!"name = {parentName.quote}"
        , "path = \"..\""
        ]
    | none => ""
  String.intercalate "\n"
    [ s!"name = {pkgName.quote}"
    , s!"defaultTargets = [{specLib.quote}]"
    , ""
    , "[[require]]"
    , "name = \"lean-intent\""
    , "git = \"https://github.com/rbeauchamp/lean-intent\""
    , s!"rev = {rev.quote}"
    ] ++ parentBlock ++ "\n" ++ String.intercalate "\n"
    [ ""
    , "[leanOptions]"
    , "autoImplicit = false"
    , "relaxedAutoImplicit = false"
    , "warningAsError = true"
    , "linter.redundantVisibility = true"
    , "linter.omit = true"
    , "linter.extra.dupNamespace = true"
    , "linter.extra.unnecessarySeqFocus = true"
    , "linter.extra.unreachableTactic = true"
    , ""
    , "[[lean_lib]]"
    , s!"name = {specLib.quote}"
    , s!"globs = [{(specLib ++ ".+").quote}]"
    , ""
    ]

@[expose] def renderRequireSnippet (rev : String) : String :=
  String.intercalate "\n"
    [ "[[require]]"
    , "name = \"lean-intent\""
    , "git = \"https://github.com/rbeauchamp/lean-intent\""
    , s!"rev = {rev.quote}"
    ]

@[expose] def starterOwnersStatement (project owner : LeanIntent.Ident) : LeanIntent.Statement where
  project := project
  id := LeanIntent.Word.of "owners-1"
  date := ⟨2026, 1, 1, by decide⟩
  source := .words "Initial owners declaration."
  body := .owners ⟨[⟨owner, []⟩], none⟩

@[expose] def renderOwnersStatement (project owner : LeanIntent.Ident) : String :=
  LeanIntent.Statement.print (starterOwnersStatement project owner)

theorem renderOwnersStatement_parses (project owner : LeanIntent.Ident) :
    LeanIntent.Statement.parse (renderOwnersStatement project owner) =
      some (starterOwnersStatement project owner) :=
  LeanIntent.Statement.parse_print _

@[expose] def starterHeaderLines (specLib : String) : List String :=
  [ "module"
  , ""
  , "public import LeanIntent.Degenerate"
  , "public import LeanIntent.Required"
  , ""
  , "public section"
  , ""
  , s!"namespace {specLib}.Starter"
  , ""
  , "open LeanIntent"
  , ""
  ]

@[expose] def starterBodyLines : List String :=
  [ "@[expose] def Doubles (p : Nat × Nat) : Prop := p.2 = 2 * p.1"
  , ""
  , "@[expose] def starterRecord : IntentRecord (Nat → Nat) where"
  , "  shape := .function _ _"
  , "  dom := []"
  , "  props := [⟨\"doubles every input\", fun f => ∀ n, Doubles (n, f n)⟩]"
  , "  vocab := [⟨\"Doubles\", Nat × Nat, Doubles⟩]"
  , ""
  , "theorem starter_meets_iff {f : Nat → Nat} :"
  , "    starterRecord.Meets f ↔ ∀ n, Doubles (n, f n) := by"
  , "  simp [IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props, starterRecord]"
  , ""
  , "theorem starter_meets_double : starterRecord.Meets (fun n => 2 * n) :="
  , "  starter_meets_iff.mpr fun _ => rfl"
  , ""
  , "theorem starter_o2 : O2 starterRecord := by"
  , "  refine (o2_correct _).mpr ⟨⟨fun n => 2 * n, fun _ h => nomatch h⟩, ?_⟩"
  , "  intro p hp"
  , "  rcases List.mem_singleton.mp hp with rfl"
  , "  exact ⟨(0, 0), rfl⟩"
  , ""
  , "theorem starter_o2Run : O2Run starterRecord :="
  , "  o2Run_of_meets starter_meets_double"
  , ""
  , "theorem starter_o3 : O3 starterRecord := by"
  , "  refine (o3_correct _).mpr ?_"
  , "  intro p hp"
  , "  rcases List.mem_singleton.mp hp with rfl"
  , "  exact ⟨fun _ => 0, fun h => by have h1 := h 1; simp [Doubles] at h1⟩"
  , ""
  , "theorem starter_o4 : O4 starterRecord :="
  , "  o4_function starterRecord rfl"
  , ""
  , "theorem starter_o5 : O5 starterRecord .eq := by"
  , "  refine (o5_correct _ _).mpr fun u v hu hv => ?_"
  , "  have hu' := starter_meets_iff.mp hu"
  , "  have hv' := starter_meets_iff.mp hv"
  , "  funext n"
  , "  exact (hu' n).trans (hv' n).symm"
  , ""
  , "theorem starter_verdicts : Verdicts starterRecord [false, false] := by"
  , "  show ¬ starterRecord.Meets (fun _ => 0) ∧ ¬ starterRecord.Meets (fun n => n) ∧ True"
  , "  refine ⟨fun h => ?_, fun h => ?_, trivial⟩"
  , "  · have h1 := starter_meets_iff.mp h 1"
  , "    simp [Doubles] at h1"
  , "  · have h1 := starter_meets_iff.mp h 1"
  , "    simp [Doubles] at h1"
  , ""
  , "@[expose] def starterExplained : Explanation starterRecord where"
  , "  shape := ⟨\"a total function from Nat to Nat\", \"non-functions\", \"any doubling function\", \"unique\"⟩"
  , "  dom := []"
  , "  props := [⟨\"returns 2 * n for every natural number n\", \"functions returning wrong values\", \"only fun n => 2 * n\", \"none\"⟩]"
  , "  vocab := [⟨\"y equals 2 * x\", \"pairs where y ≠ 2 * x\", \"every pair (n, 2 * n)\", \"none\"⟩]"
  , "  restatement := .unconfirmed"
  , "  consequences := []"
  , ""
  , "@[expose] def starterDeliverable : Deliverable (Nat → Nat) where"
  , "  record := starterRecord"
  , "  explanation := starterExplained"
  , "  answers := []"
  , "  keeps := (keeps_correct starterRecord []).mpr fun _ h => nomatch h"
  , ""
  , "@[expose] def starterAwaiting : AwaitingImplementation starterDeliverable where"
  , "  reason := \"Starter deliverable awaiting owner confirmation and implementation.\""
  , ""
  , "@[expose] def starterRequired : Required starterDeliverable where"
  , "  o2 := starter_o2"
  , "  o2Run := .proved starter_o2Run"
  , "  o3 := starter_o3"
  , "  o4 := starter_o4"
  , "  freedom := .eq"
  , "  o5 := starter_o5"
  , "  comparison := .cases [⟨starter_meets_double⟩]"
  , "    \"Starter placeholder; replace with an independent Step 3 blind formalization comparison.\""
  , "  additional := [⟨starter_verdicts⟩]"
  , ""
  ]

@[expose] def starterOwnersLogLines (project owner : LeanIntent.Ident) : List String :=
  [ "@[expose] def ownersLog : OwnersLog where"
  , "  statements := [r#\"" ++ renderOwnersStatement project owner ++ "\"#]"
  , ""
  ]

@[expose] def starterFooterLines (specLib : String) : List String :=
  [ s!"end {specLib}.Starter"
  , ""
  ]

@[expose] def renderStarterModuleLines (specLib : String) (project : LeanIntent.Ident)
    (ownersLog? : Option LeanIntent.Ident := none) : List String :=
  let ownersBlock := match ownersLog? with
    | some owner => starterOwnersLogLines project owner
    | none => []
  starterHeaderLines specLib ++ starterBodyLines ++ ownersBlock ++ starterFooterLines specLib

@[expose] def renderStarterModule (specLib : String) (project : LeanIntent.Ident)
    (ownersLog? : Option LeanIntent.Ident := none) : String :=
  String.intercalate "\n" (renderStarterModuleLines specLib project ownersLog?)

@[expose] def listHasSub (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | c :: cs => needle.isPrefixOf (c :: cs) || listHasSub needle cs

theorem starterBodyLines_no_ownersLog_or_confirmed :
    starterBodyLines.all (fun line =>
      !listHasSub "OwnersLog".toList line.toList &&
      !listHasSub ".confirmed".toList line.toList) = true := by
  decide +kernel

theorem starterBodyLines_has_unconfirmed :
    "  restatement := .unconfirmed" ∈ starterBodyLines := by
  simp [starterBodyLines]

theorem starterBodyLines_has_required :
    "@[expose] def starterRequired : Required starterDeliverable where" ∈ starterBodyLines := by
  simp [starterBodyLines]

theorem string_append_ne_of_head {a b target : String} {c₁ c₂ : Char}
    (ha : a.toList.head? = some c₁) (ht : target.toList.head? = some c₂) (hne : c₁ ≠ c₂) :
    a ++ b ≠ target := by
  intro h
  have hl := congrArg (fun s => s.toList.head?) h
  rw [String.toList_append] at hl
  cases hlist : a.toList with
  | nil => simp [hlist] at ha
  | cons x xs =>
    simp [hlist] at ha hl
    rw [ht] at hl
    exact hne (ha.symm.trans (Option.some.inj hl))

theorem renderStarterModuleLines_none_no_ownersLog (specLib : String) (project : LeanIntent.Ident) :
    "@[expose] def ownersLog : OwnersLog where" ∉
      renderStarterModuleLines specLib project none := by
  intro h
  simp only [renderStarterModuleLines, List.append_nil, List.mem_append] at h
  rcases h with (h | h) | h
  · simp only [starterHeaderLines, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h.symm
        (string_append_ne_of_head (a := "namespace ") (b := specLib ++ ".Starter")
          (c₁ := 'n') (c₂ := '@') (by decide +kernel) (by decide +kernel) (by decide))
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · have hall := List.all_eq_true.mp starterBodyLines_no_ownersLog_or_confirmed _ h
    exact absurd hall (by decide +kernel)
  · simp only [starterFooterLines, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact absurd h.symm
        (string_append_ne_of_head (a := "end ") (b := specLib ++ ".Starter")
          (c₁ := 'e') (c₂ := '@') (by decide +kernel) (by decide +kernel) (by decide))
    · exact absurd h (by decide)

theorem renderStarterModuleLines_some_has_ownersLog (specLib : String)
    (project owner : LeanIntent.Ident) :
    "@[expose] def ownersLog : OwnersLog where" ∈
      renderStarterModuleLines specLib project (some owner) := by
  simp [renderStarterModuleLines, starterOwnersLogLines]

theorem renderStarterModuleLines_has_unconfirmed (specLib : String) (project : LeanIntent.Ident)
    (ownersLog? : Option LeanIntent.Ident) :
    "  restatement := .unconfirmed" ∈ renderStarterModuleLines specLib project ownersLog? := by
  simp [renderStarterModuleLines, starterBodyLines_has_unconfirmed]

theorem renderStarterModuleLines_has_required (specLib : String) (project : LeanIntent.Ident)
    (ownersLog? : Option LeanIntent.Ident) :
    "@[expose] def starterRequired : Required starterDeliverable where" ∈
      renderStarterModuleLines specLib project ownersLog? := by
  simp [renderStarterModuleLines, starterBodyLines_has_required]

end LeanIntentCLI
