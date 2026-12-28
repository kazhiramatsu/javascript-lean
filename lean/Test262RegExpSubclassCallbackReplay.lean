import Test262RegExpSubclassCallbackPipe

/-! Untrusted checkpoint proposals. Reusing the old prefix is
an optimization only. All five equalities check full state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback.Phases
open Objects
open RegExpSubclass (Scene)
open RegExpSubclass.ForOf.Cuts (Delta)

structure Mark where
  before : Delta
  request : Option Request
  entered : Delta
  routeValues : Option (Request × Values.Text × Values.Text)
  scanned : Delta
  results : Option (Request × Values.Text × List ObjectId)
  after : Delta
  reply : Option (Request × Values.Text)
  deriving Lean.ToExpr

def append (s : Scene) (d : Delta) : Scene :=
  ⟨⟨s.heap.nodes ++ d.nodes,d.extra⟩,d.source,d.kind,d.index⟩

def opening (s : Scene) (ms : List Mark) (n : Nat) : Start :=
  match ms.drop n with
  | [] => (s,none)
  | m :: _ => (append s m.before,m.request)

def preparedCall (s : Scene) (ms : List Mark) (n : Nat) : Ready :=
  match ms.drop n with
  | [] => (s,none)
  | m :: _ => (append s m.entered,m.routeValues)

def found (s : Scene) (ms : List Mark) (n : Nat) : Found :=
  match ms.drop n with
  | [] => (s,none)
  | m :: _ => (append s m.scanned,m.results)

def answering (s : Scene) (ms : List Mark) (n : Nat) : Result :=
  match ms.drop n with
  | [] => (s,none)
  | m :: _ => (append s m.after,m.reply)

theorem staged {strict : Bool} {p : Program} {ds : List Delta} {n : Nat} (ms : List Mark)
    (first : beginStep strict p.thrown (checkpoint ds n) ((plan p).drop n) =
      some (opening (checkpoint ds n) ms n))
    (second : prepareCall strict p.thrown (opening (checkpoint ds n) ms n) =
      some (preparedCall (checkpoint ds n) ms n))
    (third : gather strict p.thrown (preparedCall (checkpoint ds n) ms n) =
      some (found (checkpoint ds n) ms n))
    (fourth : render strict p.thrown (found (checkpoint ds n) ms n) =
      some (answering (checkpoint ds n) ms n))
    (last : endStep strict (answering (checkpoint ds n) ms n) =
      some (checkpoint ds (n+1))) : Step strict p ds n :=
  connected first (piped second third fourth) last

end JsProof.Test262.RegExpSubclassCallback.Phases
