import Test262StringFunctionSpanFrame

/-! Global function instantiation puts the callable reference in the
binding before any statement runs. The chosen name is disjoint from
all reads of the projected global object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringFunctionSpan
open Objects
open Objects.Strings (Segment)
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringReplaceConstruct (functionBinding functionPrototypeBinding)

open TopLevel (Env globalWrite)
open RegExpMatch (Resolved resolved)

def env (m : Segment) : Env := ⟨((initial m).node globalId).getD {},[]⟩

def free (m : Segment) (id : String) :=
  decide ((env m).target.own (key id) = none ∧ (env m).target.extensible = true)

def Hoisted (m : Segment) (id : String) :=
  (env m).target.own (key id) = none ∧ (env m).target.extensible = true ∧
    ∀ strict, (globalWrite (env m) (key id) (.object fn)).read (.script strict) (key id) =
      some (.object fn)

theorem hoisted {id : String} (ok : free m id = true) : Hoisted m id := by
  obtain ⟨a,b⟩ := of_decide_eq_true ok
  exact ⟨a,b,fun strict => TopLevel.read_script rfl strict _⟩

def Installed (m : Segment) :=
  Fresh (initial m) fn (declared m) ∧
    Fresh (declared m) valueFn (allocate (declared m)) ∧
    Written (allocate (declared m)) fn Conversion.valueOfKey valueFn ∧
      match m with
      | .substring => installed .substring = valued .substring
      | .slice => Fresh (valued .slice) selfFn (allocate (valued .slice)) ∧
          Written (allocate (valued .slice)) fn Conversion.toStringKey selfFn

theorem installation (m : Segment) : Installed m := by
  cases m with
  | substring => exact ⟨fresh _,fresh _,set_iff.mpr rfl,rfl⟩
  | slice => exact ⟨fresh _,fresh _,set_iff.mpr rfl,fresh _,set_iff.mpr rfl⟩

def before (m : Segment) :=
  put (installed m) functionPrototype (key (method m)) spanId

def ownerReads (m : Segment) : List RegExpMatch.Lookup :=
  [functionBinding,functionPrototypeBinding] ++ StringPattern.constructor ++
    [⟨13,key (method m),.object spanId⟩]

def Callee (m : Segment) (h : World) (i : ObjectId) :=
  Get getter h i (key (method m)) (.object i) 3 (.normal (.object spanId),h)

theorem borrowed (m : Segment) :
    Resolved (installed m) (ownerReads m) ∧
    Written (installed m) functionPrototype (key (method m)) spanId ∧
    Callee m (before m) fn := by
  cases m <;> exact ⟨resolved rfl,set_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.StringFunctionSpan
