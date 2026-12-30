import Test262RegExpDirectionalRealm

/-! Direct exec evaluates the literal operand first. In a primitive
String match call method lookup precedes creation of the pattern. Both
dispatch paths preserve the post-call state and observable result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

namespace JsProof.Test262.RegExpDirectional
open Objects
open Objects.RegExpDirections (Term Rule Dir)
open Values (Text Datum)

open StringScripts (State World)
open StringMatchIterator (builtinExec)
open RegExpMatch (Lookup)
open RegExpTemplate (text)

def execRead (i : ObjectId) : Lookup := ⟨i,RegExpExec.execKey,.object builtinExec⟩

def direct (x : Frame) (p : Rule) (s : Text) (h : World) :
    Option (Objects.Value × World) := do
  guard ((execRead x.id).check h)
  let (.normal subject,t) ← Strings.toText (native x).strings h (text s) | none
  let (.normal answer,w) ← RegExpDirections.run (native x) p t x.id subject | none
  return (RegExpUnit.external answer,w)

def Direct (x : Frame) (p : Rule) (s : Text) (h : World) (v : Objects.Value) (w : World) :=
  (execRead x.id).Read h ∧
    ∃ subject t answer, Strings.Coerced (native x).strings h (text s) .string
      (native x).strings.codec.asText (.normal subject,t) ∧
      RegExpDirections.Executed (native x) p t x.id subject (.normal answer,w) ∧
      v = RegExpUnit.external answer

theorem direct_ok (ok : direct x p s h = some (v,w)) : Direct x p s h v w := by
  obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨converted,t⟩,coercion,done⟩ := Assign.bind_some_iff.mp ok
  cases converted with
  | typeError | throwValue => cases done
  | normal subject =>
    obtain ⟨⟨result,u⟩,run,rest⟩ := Assign.bind_some_iff.mp done
    cases result with
    | typeError | throwValue => cases rest
    | normal answer =>
      cases rest
      exact ⟨Lookup.read (GeneratorMeta.guarded read),subject,t,answer,
        Strings.coerce_iff.mp coercion,RegExpDirections.run_iff.mp run,rfl⟩

inductive Method where
  | exec | matching
  deriving Lean.ToExpr, DecidableEq, Repr

def lookup (s : Text) (h : World) : Option World := do
  let m := StringPattern.Method.matching
  let (.normal (.object i),t) ← m.lookup h (text s) | none
  guard (decide (i = m.owner))
  return t

theorem lookup_ok (ok : lookup s h = some t) :
    StringPattern.Selected .matching h (text s) t := by
  obtain ⟨out,read,last⟩ := Assign.bind_some_iff.mp ok
  split at last
  next =>
    obtain ⟨_,eq,done⟩ := Assign.bind_some_iff.mp last
    cases done
    have e := of_decide_eq_true (GeneratorMeta.guarded eq)
    rw [e] at read
    exact StringPattern.selected read
  next => cases last

def call (p : Literal) (s : Text) (h : World) : Method → Option (Objects.Value × World)
  | .exec =>
    let (x,t) := allocate p h
    direct x p.rule s t
  | .matching => do
    let u ← lookup s h
    let (x,v) := allocate p u
    let (.normal (some answer),t) ← invoke x p.rule s v | none
    return (answer,t)

inductive Called (p : Literal) (s : Text) (h : World) :
    Method → Objects.Value → World → Prop where
  | exec : Allocated p h x t → Direct x p.rule s t result w → Called p s h .exec result w
  | matching : StringPattern.Selected .matching h (text s) u → Allocated p u x v →
      Invoked x p.rule s v result w → Called p s h .matching result w

theorem called (ok : call p s h m = some (result,w)) : Called p s h m result w := by
  cases m with
  | exec => exact .exec (allocated p h) (direct_ok ok)
  | matching =>
    obtain ⟨u,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨out,hit,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next => cases last;exact .matching (lookup_ok read) (allocated p u) (invoked hit)
    next => cases last

end JsProof.Test262.RegExpDirectional
