import Test262RegExpMeasuredRealm
import Test262RegExpDirectionalCall

/-! Both direct and protocol entry points select the same bounded
matcher. In a String call method resolution precedes evaluation of
the literal argument. The array is materialized during execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMeasured
open Objects
open Values (Text Datum)
open Objects.RegExpMeasured (Term Rule)

open RegExpDirectional (Frame Method native execRead)
open StringScripts (World)
open RegExpMatch (Lookup)
open RegExpTemplate (text)

def direct (x : Frame) (p : Rule) (s : Text) (h : World) :
    Option (Objects.Value × World) := do
  guard ((execRead x.id).check h)
  let (.normal subject,t) ← Strings.toText (native x).strings h (text s) | none
  let (.normal answer,w) ← Objects.RegExpMeasured.run (native x) p t x.id subject | none
  return (RegExpUnit.external answer,w)

def Direct (x : Frame) (p : Rule) (s : Text) (h : World) (v : Objects.Value) (w : World) :=
  (execRead x.id).Read h ∧
    ∃ subject t answer, Strings.Coerced (native x).strings h (text s) .string
      (native x).strings.codec.asText (.normal subject,t) ∧
      Objects.RegExpMeasured.Executed (native x) p t x.id subject (.normal answer,w) ∧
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
        Strings.coerce_iff.mp coercion,Objects.RegExpMeasured.run_iff.mp run,rfl⟩

def call (p : Literal) (s : Text) (h : World) : Method → Option (Objects.Value × World)
  | .exec =>
    let (x,t) := allocate p h
    direct x p.rule s t
  | .matching => do
    let u ← RegExpDirectional.lookup s h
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
    next => cases last;exact .matching (RegExpDirectional.lookup_ok read) (allocated p u) (invoked hit)
    next => cases last

end JsProof.Test262.RegExpMeasured
