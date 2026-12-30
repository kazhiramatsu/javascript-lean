import Test262RegExpCallableResultRealm
import ObjectArrayLiteralStep

/-! Evaluate the dense source array left to right, allocating
nested objects before inserting each value. Values are preserved
by identity and are obtained again at the iterator steps. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecFallback
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text Frame Created create created library)
open RegExpCallableResult (initial iteratorPath matchPath)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open Iteration

inductive Atom where
  | primitive (d : Datum)
  | iterator
  | ordinary
  | array
  | regexp (letter : Nat)
  deriving Lean.ToExpr

def empty := Arrays.build (some 1) 0 []
def symbol := Objects.Value.symbol Symbols.Constant.iterator.id

def evaluate (h : World) : Atom → Option (Objects.Value × World)
  | .primitive d => some (.primitive d,h)
  | .iterator => if resolve h iteratorPath then some (symbol,h) else none
  | .ordinary => some (.object h.nodes.length,(h.allocate (proto 0)).2)
  | .array => some (.object h.nodes.length,(h.allocate empty).2)
  | .regexp c => do
    let (x,t) ← create true [c] [] h
    return (.object x.id,t)

inductive Evaluated (h : World) : Atom → Objects.Value → World → Prop where
  | primitive : Evaluated h (.primitive d) (.primitive d) h
  | iterator : Resolved h iteratorPath → Evaluated h .iterator symbol h
  | ordinary : h.node i = none → h.allocate (proto 0) = (i,t) → Evaluated h .ordinary (.object i) t
  | array : h.node i = none → h.allocate empty = (i,t) → Evaluated h .array (.object i) t
  | regexp : Created true [c] [] h x t → Evaluated h (.regexp c) (.object x.id) t

theorem evaluated (ok : evaluate h a = some (v,t)) : Evaluated h a v t := by
  cases a with
  | primitive => cases ok; exact .primitive
  | iterator =>
    rw [evaluate] at ok
    split at ok
    next yes => cases ok; exact .iterator (resolved yes)
    next => cases ok
  | ordinary => cases ok; exact .ordinary (h.allocate_fresh (proto 0)) rfl
  | array => cases ok; exact .array (h.allocate_fresh empty) rfl
  | regexp =>
    obtain ⟨⟨x,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .regexp (created hit)

def fill (i : ObjectId) : List Atom → Nat → World → Option (List Objects.Value × World)
  | [],_,h => some ([],h)
  | a :: as',n,h => do
    let (v,t) ← evaluate h a
    let w ← Arrays.insertAtEnd t i n v
    let (vs,u) ← fill i as' (n+1) w
    return (v :: vs,u)

inductive Filled (i : ObjectId) :
    List Atom → Nat → World → List Objects.Value → World → Prop where
  | nil : Filled i [] n h [] h
  | cons : Evaluated h a v t → Arrays.Inserted t i n v w →
      Filled i rest (n+1) w vs u → Filled i (a :: rest) n h (v :: vs) u

theorem filled (ok : fill i items n h = some (vs,t)) : Filled i items n h vs t := by
  induction items generalizing vs n h with
  | nil => cases ok; exact .nil
  | cons a rest ih =>
    obtain ⟨⟨v,u⟩,hit,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨w,write,rest⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨_,_⟩,tail,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .cons (evaluated hit) (Arrays.inserted write) (ih tail)

theorem Filled.length (ok : Filled i items n h vs t) : vs.length = items.length := by
  induction ok with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.RegExpExecFallback
