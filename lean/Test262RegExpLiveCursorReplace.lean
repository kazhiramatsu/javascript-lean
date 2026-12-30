import Test262RegExpLiveCursorMatch

/-! Symbol.replace also snapshots flags before its first exec.
With an initially non-global receiver there is exactly one attempt,
even if valueOf installs a global matcher. Feed the actual resulting
array or null to the ordinary template renderer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpReload (Ran)
open Objects.RegExpMatches (request)
open RegExpReplace (Scanned scan scan_iff Prepared finish finish_iff)
open RegExpCore (AnswerId)

theorem scanned (prior : Ready x p m s)
    (ran : Ran (engine x p) m x.id s (.normal v,t)) :
    Scanned (library x p m).exec (request x.id s (flags p)) 1 m.heap
      (.normal v.toList,t) := by
  apply scan_iff.mp
  cases v with
  | some i => exact RegExpReplace.single (fuel := 0) prior.single (dynamic prior ran)
  | none =>
    rw [scan,prior.single,ite_eq_right (by decide)]
    exact RegExpReplace.miss (q := request x.id s (flags p)) (fuel := 0) (dynamic prior ran)

theorem prepared (x : Hook) (p : Parsed) (m : Machine) (ok : Text.Representable r) :
    Prepared (library x p m) m.heap (text r) (.normal (.template r),m.heap) := by
  have plain : RegExpReplace.callable (library x p m) m.heap (text r) = false := rfl
  rw [Prepared,plain,ite_eq_right (by decide)]
  exact .normal (cast_text ok) rfl

def render (x : Hook) (p : Parsed) (m : Machine) (s r : Text) (v : AnswerId) (t : World) :=
  finish (RegExpReplace.render (library x p m).exec RegExpReplace.unboxed
    RegExpSubstitution.budget) (.template r) s v.toList t

theorem replaced (prior : Ready x p m s)
    (ran : Ran (engine x p) m x.id s (.normal v,t))
    (ok : Text.Representable r) (done : render x p m s r v t = some out) :
    RegExpSubstitution.Applied (library x p m) m.heap (.object x.id) (text s) (text r) out := by
  exact .normal (cast_text prior.subject) (.normal (prepared x p m ok)
    (.normal prior.read (.normal (cast_text prior.converted)
      (.normal (scanned prior ran) (finish_iff.mp done)))))

end JsProof.Test262.RegExpLiveCursor
