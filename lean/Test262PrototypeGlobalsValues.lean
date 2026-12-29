import Test262PrototypeGlobalsRealm

/-! Paths return a value and its original base, needed for a subsequent
method call. Strings naming absent, unmodelled methods are rejected.
A Script write may introduce a fresh unreserved field. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeGlobals
open Objects
open Values (Text Datum)
open DescriptorScripts (V)

structure Path where
  base : String
  fields : List String
  deriving Repr, Lean.ToExpr

inductive Atom where
  | scalar (v : Datum)
  | path (p : Path)
  deriving Repr, Lean.ToExpr

def supported (k : Text) :=
  ["prototype","constructor","length","name","toString","call","apply","bind","valueOf",
   "hasOwnProperty","isPrototypeOf","propertyIsEnumerable","toLocaleString",
   "writable","enumerable","configurable","value"].any (fun x => k == Assignments.ascii x)

def allowed (h : World) (k : Text) := supported k || h.extra.extras.contains k

def fresh (k : Text) :=
  !supported k && DescriptorScripts.ordinaryName k &&
    !["caller","arguments"].any (fun x => k == Assignments.ascii x) &&
    !(Properties.standard "Object").any (fun m => k == Assignments.ascii m.key)

def rootValue (h : World) (x : String) : Option V :=
  if x == "Object" || x == "Function" then read h global (key x)
  else h.extra.locals.lookup x

abbrev Reference := Option ObjectId × V

def traverse (h : World) (ref : Reference) : List String → Option Reference
  | [] => some ref
  | x::xs => do
    let .object i := ref.2 | none
    guard (allowed h (Assignments.ascii x))
    traverse h (some i,← read h i (key x)) xs

def resolve (h : World) (p : Path) : Option Reference := do
  traverse h (none,← rootValue h p.base) p.fields

def atom (h : World) : Atom → Option V
  | .scalar d => some (.primitive d)
  | .path p => do return (← resolve h p).2

def objectAt (h : World) (p : Path) : Option ObjectId := do
  let (_,.object i) ← resolve h p | none
  return i

def boolean (b : Bool) : V := .primitive (.flag b)

def typeOf : V → V
  | .object i =>
    .primitive (.text (Assignments.ascii (if callable i then "function" else "object")))
  | v => .primitive (.text (Assignments.ascii (DescriptorScripts.typeofValue DescriptorScripts.fresh v)))

def assign (h : World) (p : Path) (k : Text) (x : Atom) : Option World := do
  let i ← objectAt h p
  guard ((i == root || i == parent) && fresh k)
  let v ← atom h x
  let (.normal true,t) ← Objects.set invoke h i (.string k) v (.object i) h.nodes.length | none
  return {t with extra := {t.extra with extras := k :: t.extra.extras}}

def Assigned (h : World) (p : Path) (k : Text) (x : Atom) (u : World) :=
  ∃ i v t, objectAt h p = some i ∧ ((i == root || i == parent) && fresh k) = true ∧
    atom h x = some v ∧
    Objects.Set invoke h i (.string k) v (.object i) h.nodes.length (.normal true,t) ∧
    u = {t with extra := {t.extra with extras := k :: t.extra.extras}}

theorem assigned_iff {h u : World} {p : Path} {k : Text} {x : Atom} :
    assign h p k x = some u ↔ Assigned h p k x u := by
  constructor
  · intro ok
    obtain ⟨i,base,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨valid,more⟩ := DescriptorScripts.guard_then.mp rest
    obtain ⟨v,value,last⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨c,t⟩,effect,eq⟩ := Assign.bind_some_iff.mp last
    cases c with
    | normal b =>
      cases b <;> cases eq
      exact ⟨i,v,t,base,valid,value,Objects.set_iff.mpr effect,rfl⟩
    | _ => cases eq
  · rintro ⟨i,v,t,base,valid,value,effect,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨i,base,DescriptorScripts.guard_then.mpr
      ⟨valid,Assign.bind_some_iff.mpr ⟨v,value,Assign.bind_some_iff.mpr
        ⟨(.normal true,t),Objects.set_iff.mp effect,rfl⟩⟩⟩⟩

theorem call_method :
    resolve initial ⟨"Function",["prototype","call","length"]⟩ =
      some (some 14,.primitive (.number (.ofNat 1))) := rfl

end JsProof.Test262.PrototypeGlobals
