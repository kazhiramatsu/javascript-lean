import Test262SmArrayTargetProxy

/-!
Proxy result freshness, absent own indexed properties, and observable forwarding to a distinct alternate newTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArrayTarget
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)


def resultHeap (h : Store) (proto : Nat) (n : Option Nat) :=
  (h.allocate (image proto (size n))).2

structure Constructed (h : Store) (nt proto : Nat) (n : Option Nat) : Prop where
  traps : Installed h
  seen : read h nt = some (.normal (.object proto),h)
  plain : create read h 8 (args n) nt =
    some (.normal h.nodes.length,resultHeap h proto n)
  forwarded : Forward.construct machine 2 h 11 (args n) nt =
    some (.normal h.nodes.length,resultHeap h proto n)
  returned : Allocated h proto (size n) h.nodes.length (resultHeap h proto n)
  length : Get deny (resultHeap h proto n) h.nodes.length lengthKey
    (.object h.nodes.length) 1 (.normal (num (size n)),resultHeap h proto n)

theorem constructed {h : Store} {nt proto : Nat} {n : Option Nat}
    (ok : Installed h) (seen : read h nt = some (.normal (.object proto),h))
    (small : size n ≤ Arrays.maxLength) : Constructed h nt proto n := by
  obtain ⟨plain,made⟩ := create_ok seen small
  exact ⟨ok,seen,plain,(forwarded ok (args n) nt).trans plain,made,
    ⟨_,.own made.node rfl,.data⟩⟩

theorem preserved_new_target {n : Option Nat} (small : size n ≤ Arrays.maxLength) :
    Constructed alternate 12 13 n ∧ Constructed alternate 8 4 n ∧
    (image 13 (size n)).prototype ≠ (image 4 (size n)).prototype := by
  obtain ⟨ok,other,first⟩ := alternate_read
  exact ⟨constructed ok other small,constructed ok first small,by intro h; cases h⟩

theorem no_spurious_result {n : Option Nat} (small : size n ≤ Arrays.maxLength)
    (run : Forward.construct machine 2 heap 11 (args n) 11 = some out) :
    out = (.normal 12,resultHeap heap 4 n) :=
  Option.some.inj (run.symm.trans (constructed installed proxy_read small).forwarded)

end JsProof.Test262.SmArrayTarget
