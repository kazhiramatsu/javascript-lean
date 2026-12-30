import Test262SmStrictGetAttach
import ObjectProxyQueries

/-!
GetValue uses a fresh, unobservable wrapper solely for lookup. The receiver is the original primitive throughout OrdinaryGet. An own accessor must win even when an exotic prototype would otherwise trap the read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGet
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictPut (Elements realm expr same)
open Assign (indexKey)

open Objects.Proxies.Forward

def base (x : V) (p : Nat) (s : String) : Option Unit := do
  let o ← Assign.wrapper proto x
  guard (decide (o.prototype = some p))
  guard (o.own (key s)).isNone

def HasBase (x : V) (p : Nat) (s : String) :=
  ∃ o, Assign.wrapper proto x = some o ∧ o.prototype = some p ∧ o.own (key s) = none

theorem based {x p s} (ok : base x p s = some ()) : HasBase x p s := by
  obtain ⟨o,w,ok⟩ := unpack ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  exact ⟨o,w,of_decide_eq_true (guarded eq),Option.isNone_iff_eq_none.mp (guarded ok)⟩

def agrees (pair : Pair) (s : Text) := decide (pair.dotted = s) && decide (pair.indexed = s)

def Twice (pair : Pair) (read : Text → Prop) := read pair.dotted ∧ read pair.indexed

theorem twice {pair s} (ok : agrees pair s = true) {read : Text → Prop} (returned : read s) :
    Twice pair read := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  unfold Twice
  rw [of_decide_eq_true a,of_decide_eq_true b]
  exact ⟨returned,returned⟩

def accessor (g : Nat) (v : V) (answer : Text) : Calls Unit := fun i receiver args h =>
  if i == g && decide (receiver = v) && args.isEmpty then (.normal (.primitive (.text answer)),h)
  else (.typeError,h)

theorem strict (h : Store) (g : Nat) (v : V) (answer : Text) :
    SmStrictReceiver.Frame true h v v h ∧
    accessor g v answer g v [] h = (.normal (.primitive (.text answer)),h) := by
  refine ⟨.exactValue,?_⟩
  unfold accessor
  rw [show (g == g) = true from Nat.beq_refl _,decide_eq_true (rfl : v = v)]
  rfl

def localRead (x : V) (h : Store) (p g : Nat) (value : Text) (r : Pair) : Option Unit := do
  base x p "getter"
  let o ← h.node p
  guard (decide (o.own (key "getter") = some (.accessor (some g) none false false)))
  guard (agrees r value)

def Local (x : V) (h : Store) (p g : Nat) (value : Text) (r : Pair) :=
  HasBase x p "getter" ∧ Twice r (fun answer =>
    SmStrictReceiver.Frame true h x x h ∧
    Get (accessor g x value) h p (key "getter") x 1 (.normal (.primitive (.text answer)),h))

theorem local_get {x h p g v r} (ok : localRead x h p g v r = some ()) :
    Local x h p g v r := by
  obtain ⟨⟨⟩,boxed,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,own,ok⟩ := unpack ok
  have slot : o.own (key "getter") = some (.accessor (some g) none false false) :=
    of_decide_eq_true (guarded own)
  refine ⟨based boxed,twice (guarded ok) ⟨.exactValue,_,.own node slot,?_⟩⟩
  rw [← (strict h g x v).2]
  exact .getter

def chain (x : V) (h : Store) (p : Nat) (q : Proxy) (s : String) : Option Unit := do
  base x p s
  let o ← h.node p
  guard (o.own (key s)).isNone
  guard (decide (o.prototype = some q.object))
  guard (decide (q.target ≠ q.object))

structure Reaches (x : V) (h : Store) (p : Nat) (q : Proxy) (s : String) : Prop where
  boxed : HasBase x p s
  parent : ∃ o, h.node p = some o ∧ o.own (key s) = none ∧ o.prototype = some q.object
  other : q.target ≠ q.object

theorem reached {x h p q s} (ok : chain x h p q s = some ()) : Reaches x h p q s := by
  obtain ⟨⟨⟩,a,ok⟩ := unpack ok
  obtain ⟨o,b,ok⟩ := unpack ok
  obtain ⟨_,c,ok⟩ := unpack ok
  obtain ⟨_,d,e⟩ := unpack ok
  exact ⟨based a,⟨o,b,Option.isNone_iff_eq_none.mp (guarded c),of_decide_eq_true (guarded d)⟩,
    of_decide_eq_true (guarded e)⟩

end JsProof.Test262.SmStrictGet
