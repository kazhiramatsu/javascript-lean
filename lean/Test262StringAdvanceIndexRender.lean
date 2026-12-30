import Test262StringAdvanceIndexSplit

/-! Separate global match collection from substitution. Every intermediate object ID belongs to the same checked heap. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)


def selected (p : Plan) (u : Realm) (s : Text) :=
  let ops := library (p.atHeap u)
  RegExpReplace.scan ops.exec (Objects.RegExpMatches.request p.id s (canonical p))
    (ops.budget s) u.heap

def rendering (p : Plan) (u : Realm) (s r : Text) (ids : List ObjectId) (t : Realm) :=
  let ops := library (p.atHeap u)
  let render := RegExpReplace.render ops.exec RegExpReplace.unboxed RegExpSubstitution.budget
  RegExpReplace.finish render (.template r) s ids t.heap

theorem replaced (p : Plan) (u : Ticket) (s r : Text) (ids : List ObjectId) (middle : Ticket)
    (v : Objects.Value) (t : Ticket)
    (arg : Strings.toText (library (p.atHeap (restart u))).exec.strings (restart u).heap
      (text s) = some (.normal s,(restart u).heap))
    (rep : RegExpReplace.prepare (library (p.atHeap (restart u))) (restart u).heap
      (text r) = some (.normal (.template r),(restart u).heap))
    (flags : RegExpFlags.access (library (p.atHeap (restart u))).exec.getter
      (library (p.atHeap (restart u))).flagsGetter (library (p.atHeap (restart u))).exec.fuel
      (restart u).heap p.id Protocol.flags =
        some (.normal (text (canonical p)),(restart u).heap))
    (spelling : Strings.toText (library (p.atHeap (restart u))).exec.strings (restart u).heap
      (text (canonical p)) = some (.normal (canonical p),(restart u).heap))
    (captured : selected p (restart u) s = some (.normal ids,(restart middle).heap))
    (rendered : rendering p (restart u) s r ids (restart middle) =
      some (.normal v,(restart t).heap)) :
    evaluate (p.atHeap (restart u)) (.replace r) (restart u).heap (text s) =
      some (.normal v,(restart t).heap) := by
  apply evaluate_iff.mpr
  exact Outcome.Follows.normal (Strings.coerce_iff.mp arg)
    (Outcome.Follows.normal (RegExpReplace.prepare_iff.mp rep)
      (Outcome.Follows.normal (RegExpFlags.access_iff.mp flags)
        (Outcome.Follows.normal (Strings.coerce_iff.mp spelling)
          (Outcome.Follows.normal (RegExpReplace.scan_iff.mp captured)
            (RegExpReplace.finish_iff.mp rendered)))))

end JsProof.Test262.StringAdvanceIndex
