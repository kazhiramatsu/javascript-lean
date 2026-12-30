import Test262SmStrictGetProxy

/-!
With no handler method, the receiver survives delegation to an ordinary accessor on the captured target. The method lookup and the final target dereference share one unchanged heap.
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

open Objects.Proxies.Forward (get_forwards read_base)
open SmStrictReceiver (ordinaryObj)

def through (x : V) (h : Store) (p : Nat) (q : Proxy) (b : Body) : Option Unit := do
  chain x h p q "getter2"
  method q h .undef
  let o ← h.node q.target
  guard (decide (o.own (key "getter2") = some (.accessor (some q.method) none true true)))
  guard (agrees b.forwarded b.second)

def Relay (x : V) (h : Store) (q : Proxy) (b : Body) (answer : Text) :=
  let ops := q.queries x b
  ops.readMethod h q.handler = some (.normal none,h) ∧
  SmStrictReceiver.Frame true h x x h ∧
  Get ops.accessors h q.target (key "getter2") x h.nodes.length
     (.normal (.primitive (.text answer)),h) ∧
  Objects.Proxies.Forward.read ops (key "getter2") x 2 h q.object =
    some (.normal (.primitive (.text answer)),h)

theorem forwards {x h p q b} (ok : through x h p q b = some ()) :
    Reaches x h p q "getter2" ∧ Twice b.forwarded (Relay x h q b) := by
  obtain ⟨⟨⟩,path,ok⟩ := unpack ok
  obtain ⟨⟨⟩,probe,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,own,ok⟩ := unpack ok
  have pass := reached path
  have slot : o.own (key "getter2") = some (.accessor (some q.method) none true true) :=
    of_decide_eq_true (guarded own)
  have missing : (q.queries x b).readMethod h q.handler = some (.normal none,h) := (looked probe).2
  have got : Get (q.queries x b).accessors h q.target (key "getter2") x h.nodes.length
      (.normal (.primitive (.text b.second)),h) := by
    cases size : h.nodes.length with
    | zero =>
      have nil : h.nodes = [] := List.eq_nil_of_length_eq_zero size
      unfold Heap.node at node
      rw [nil] at node
      cases node
    | succ =>
      refine ⟨_,.own node slot,?_⟩
      rw [← (strict h q.method x b.second).2]
      exact .getter
  refine ⟨pass,twice (guarded ok) ⟨missing,.exactValue,got,?_⟩⟩
  rw [get_forwards (live q x b h) missing]
  exact (read_base (target_base x b h pass.other)).mpr got

end JsProof.Test262.SmStrictGet
