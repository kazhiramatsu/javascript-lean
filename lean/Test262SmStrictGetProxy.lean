import Test262SmStrictGetAccess

/-!
A selected proxy trap receives the handler as this, the ordinary target, a property key, and the original primitive. The trap result is checked against the target's post-call descriptor before supplying either assertion.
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

open Objects.Proxies.Forward (Queries methodValue ordinaryLookup selected_get read_base get_forwards)
open Objects.Proxies (checked honorsRead)
open SmStrictReceiver (ordinaryObj)

def Proxy.lookup (q : Proxy) := ordinaryLookup calls (fun _ i => i == q.method) (key "get")

def trap (q : Proxy) (x : V) (b : Body) (h : Store) (i : Nat) (self : V) (args : List V) :
    Option (Outcome Unit V) := do
  guard (decide (i = q.method))
  guard (decide (self = .object q.handler))
  guard (decide (args = [.object q.target,.primitive (.text b.expectedKey),x]))
  pure (.normal (.primitive (.text b.trapValue)),h)

def Proxy.queries (q : Proxy) (x : V) (b : Body) : Queries Unit where
  links _ i := if i = q.object then .live q.target q.handler else .ordinary
  readMethod := q.lookup
  hasMethod _ _ := none
  accessors := accessor q.method x b.second
  trap := trap q x b

def method (q : Proxy) (h : Store) (v : V) : Option Unit := do
  let got ← Indexed.read h q.handler (key "get")
  guard (decide (got = v))

theorem looked {q h v} (ok : method q h v = some ()) :
    Get calls h q.handler (key "get") (.object q.handler) h.nodes.length (.normal v,h) ∧
    q.lookup h q.handler = some (methodValue (fun _ i => i == q.method) h v) := by
  obtain ⟨got,seen,eq⟩ := unpack ok
  have yes : got = v := of_decide_eq_true (guarded eq)
  cases yes
  have read := Indexed.get_data seen calls
  refine ⟨read,?_⟩
  rw [Proxy.lookup,ordinaryLookup,get_iff.mp read]
  rfl

def intercepted (x : V) (h : Store) (p : Nat) (q : Proxy) (b : Body) : Option Unit := do
  chain x h p q "key"
  method q h (.object q.method)
  let o ← h.node q.target
  guard (o.own (key "key")).isNone
  guard (decide (b.expectedKey = ascii "key"))
  guard (agrees b.intercepted b.trapValue)

def Dispatch (x : V) (h : Store) (q : Proxy) (b : Body) (answer : Text) :=
  let ops := q.queries x b
  ops.readMethod h q.handler = some (.normal (some q.method),h) ∧
  ops.trap h q.method (.object q.handler) [.object q.target,str "key",x] =
    some (.normal (.primitive (.text answer)),h) ∧
  Objects.Proxies.Forward.read ops (key "key") x 2 h q.object =
    some (.normal (.primitive (.text answer)),h)

theorem live (q : Proxy) (x b h) :
    (q.queries x b).links h q.object = .live q.target q.handler :=
  ite_eq_left rfl

theorem target_base {q : Proxy} (x b h) (diff : q.target ≠ q.object) :
    (q.queries x b).links h q.target = .ordinary :=
  ite_eq_right diff

theorem traps {x h p q b} (ok : intercepted x h p q b = some ()) :
    Reaches x h p q "key" ∧ b.expectedKey = ascii "key" ∧
    Twice b.intercepted (Dispatch x h q b) := by
  obtain ⟨⟨⟩,path,ok⟩ := unpack ok
  obtain ⟨⟨⟩,probe,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,missing,ok⟩ := unpack ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  have pass := reached path
  have k : b.expectedKey = ascii "key" := of_decide_eq_true (guarded eq)
  refine ⟨pass,k,twice (guarded ok) ?_⟩
  have selected : (q.queries x b).readMethod h q.handler = some (.normal (some q.method),h) := by
    change q.lookup h q.handler = _
    rw [(looked probe).2]
    change some (if (q.method == q.method) = true then _ else _) = _
    rw [ite_eq_left (show (q.method == q.method) = true from Nat.beq_refl _)]
  have called : (q.queries x b).trap h q.method (.object q.handler) [.object q.target,str "key",x] =
      some (.normal (.primitive (.text b.trapValue)),h) := by
    change trap q x b _ _ _ _ = _
    unfold trap
    rw [k]
    refine repack (x:=()) ?_ (repack (x:=()) ?_ (repack (x:=()) ?_ rfl))
    · change guard (decide (_ = _)) = _
      rw [decide_eq_true (rfl : q.method = q.method)];rfl
    · change guard (decide (_ = _)) = _
      rw [decide_eq_true (rfl : Objects.Value.object q.handler = Objects.Value.object q.handler)];rfl
    · change guard (decide (_ = _)) = _
      rw [decide_eq_true (show [Objects.Value.object q.target,str "key",x] = [.object q.target,.primitive (.text (ascii "key")),x] from rfl)];rfl
  refine ⟨selected,called,?_⟩
  have empty : o.own (key "key") = none := Option.isNone_iff_eq_none.mp (guarded missing)
  have via := selected_get (q:=q.queries x b) (k:=key "key") (n:=1) (self:=x)
    (live q x b h) selected (target_base x b h pass.other) called node
  rw [empty] at via
  exact via

end JsProof.Test262.SmStrictGet
