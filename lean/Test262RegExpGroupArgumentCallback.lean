import Test262RegExpGroupArgumentPattern

/-! The callback stores the actual second argument. A bare fallthrough
returns undefined, which is converted for the replacement separately. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpGroupArgument
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (declare declared)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)
open RegExpCallback (Action install)

def body (target : String) : Action := fun h _ args => do
  let [_,capture,_,_] := args | none
  let t ← place h target capture
  return (.normal .undef,t)

def installed (x : Frame) (target : String) (fn : ObjectId) :=
  install (library x) fn (body target)

theorem positional {m : Material} (single : m.captures = [part]) (plain : m.groups = Objects.Value.undef)
    (s : Text) : parameters s m =
    [text m.matched,argument part,.primitive (.number (.ofNat m.position)),text s] := by
  rw [parameters,single,plain];rfl

theorem absent {m : Material} (target : String) (single : m.captures = [none]) (plain : m.groups = Objects.Value.undef)
    (s : Text) (h : World) :
    (body target h .undef (parameters s m) = some (.normal .undef,t)) ↔
    place h target .undef = some t := by
  rw [positional single plain]
  change ((place h target .undef).bind (fun t => some (Objects.Completion.normal Objects.Value.undef,t))) =
    some (.normal .undef,t) ↔ _
  cases place h target .undef <;> constructor <;> intro eq <;> cases eq <;> rfl

def Records (x : Frame) (target : String) (fn : ObjectId) (s : Text) (m : Material)
    (h : World) (rep : Text) (t : World) :=
  ∃ part v, m.captures = [part] ∧ m.groups = .undef ∧
    parameters s m = [text m.matched,argument part,.primitive (.number (.ofNat m.position)),text s] ∧
    body target h .undef (parameters s m) = some (.normal .undef,v) ∧
    Placed h target (argument part) v ∧
    Strings.Coerced (installed x target fn).exec.strings v .undef .string
      (installed x target fn).exec.strings.codec.asText (.normal rep,t)

theorem records {m : Material} (single : m.captures = [part]) (plain : m.groups = .undef)
    (ok : functional (installed x target fn).exec s m (.object fn) h = some (.normal rep,t)) :
    Records x target fn s m h rep t := by
  have calls := (RegExpCallback.applies (library x) fn (body target)).mp ok
  cases calls with
  | normal hit converted =>
    have raw := hit
    rw [positional single plain] at raw
    obtain ⟨w,wrote,last⟩ := Assign.bind_some_iff.mp raw
    cases last
    exact ⟨part,_,single,plain,positional single plain s,hit,placed wrote,converted⟩

end JsProof.Test262.RegExpGroupArgument
