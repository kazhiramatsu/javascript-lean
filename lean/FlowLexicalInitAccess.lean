import FlowLexicalInitLookup

/-!
An unresolved read and an access before initialization are distinct
faults. Both reads and writes detect the temporal dead zone before a
writable check. A strict missing write fails with an unresolved reference,
while the sloppy global-creation path lies outside this lexical model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalInitComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open LexicalInit (Chain Store Site Fault Access Exit)
variable {s t u : Store} {caller strict : Bool} {v : V}
  {k : Site} {chain : Chain} {op : Access} {result : LexicalInit.Exit}


def setValue (i : Site) (strict fixed : Bool) (prior rhs : V) : Code Store LexicalInit.Exit :=
  (assign strict rhs [some ⟨prior,!fixed,fixed⟩]).bind fun
    | (.changed,[some next]) =>
      (modify (LexicalInit.initialized i false next.value)).bind fun _ => .done (.ok rhs)
    | (.typeError,_) => .done (.error (.immutable i))
    | _ => .blocked "no matching local update"

theorem setValue_eq (i : Site) (strict fixed : Bool) (prior rhs : V) (s : Store) :
    effect (setValue i strict fixed prior rhs) s =
      (do
        let localCell : AsyncNamedScope.Cell V := ⟨prior,!fixed,fixed⟩
        match ← AsyncNamedScope.assign strict rhs [some localCell] with
        | (.changed,[some next]) => pure (.ok rhs,LexicalInit.initialized i false next.value s)
        | (.typeError,_) => pure (.error (.immutable i),s)
        | _ => none) := by
  rw [setValue,sequence,assign_eq]
  cases fixed <;> rfl

def atSite (strict : Bool) (i : Site) (op : Access) : Code Store LexicalInit.Exit :=
  (cell i).bind fun
    | none => .blocked "unallocated site"
    | some ⟨_,.tdz⟩ => .done (.error (.temporal i))
    | some ⟨fixed,.initialized v⟩ =>
      match op with
      | .read => .done (.ok v)
      | .write rhs => setValue i strict fixed v rhs

def access (strict : Bool) (chain : Chain) (op : Access) : Code Store LexicalInit.Exit :=
  (resolve chain).bind fun
    | some i => atSite strict i op
    | none =>
      match op with
      | .read => .done (.error .unresolvable)
      | .write _ =>
        if strict then .done (.error .unresolvable) else .blocked "sloppy global write"

theorem access_eq (strict : Bool) (chain : Chain) (op : Access) (s : Store) :
    effect (access strict chain op) s = LexicalInit.access strict chain op s := by
  unfold access LexicalInit.access
  rw [sequence,resolve_eq]
  cases AsyncNamedScope.get chain with
  | none => cases op <;> cases strict <;> rfl
  | some i =>
    dsimp only [Option.bind,Bind.bind]
    rw [atSite,sequence,cell_eq]
    cases LexicalInit.lookup i s with
    | none => rfl
    | some b =>
      obtain ⟨fixed,slot⟩ := b
      cases slot with
      | tdz => rfl
      | initialized v =>
        cases op with
        | read => rfl
        | write rhs => exact setValue_eq ..

theorem access_iff : Trace (access strict chain op) s result t ↔
    LexicalInit.access strict chain op s = some (result,t) := by
  rw [Trace,trace_iff,access_eq]

theorem temporal {fixed} (found : AsyncNamedScope.get chain = some k)
    (uninit : LexicalInit.lookup k s = some ⟨fixed,.tdz⟩) (strict : Bool) (op : Access) :
    Trace (access strict chain op) s (.error (.temporal k)) s :=
  access_iff.mpr (LexicalInit.temporal found uninit strict op)

theorem ready {fixed} (found : AsyncNamedScope.get chain = some k)
    (init : LexicalInit.lookup k s = some ⟨fixed,.initialized v⟩) (strict : Bool) :
    Trace (access strict chain .read) s (.ok v) s :=
  access_iff.mpr (LexicalInit.ready found init strict)

theorem locked (found : AsyncNamedScope.get chain = some k)
    (init : LexicalInit.lookup k s = some ⟨true,.initialized v⟩) (strict : Bool) (rhs : V) :
    Trace (access strict chain (.write rhs)) s (.error (.immutable k)) s :=
  access_iff.mpr (LexicalInit.set_const found init strict rhs)

theorem changed (found : AsyncNamedScope.get chain = some k)
    (init : LexicalInit.lookup k s = some ⟨false,.initialized v⟩) (strict : Bool) (rhs : V) :
    Trace (access strict chain (.write rhs)) s (.ok rhs)
      (LexicalInit.initialized k false rhs s) :=
  access_iff.mpr (LexicalInit.set_let found init strict rhs)

end JsProof.Test262.LexicalInitComposition
