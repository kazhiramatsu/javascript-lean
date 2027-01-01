import FlowClassProxyLayers

/-! A live outer proxy can forward to another live proxy. A missing
    trap keeps any effects of GetMethod and preserves receiver identity.
    Only the innermost live layer supports a nonempty trap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyEffect
open Objects (ObjectId Key Heap)
open Objects.Proxies (Hooks Link)
open ObjectEffect (Code)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
    {m : Reader S Q R} {ops : Hooks S} {call : Objects.Calls S}

def Reader.layer (m : Reader S Q R) (link : Heap S → ObjectId → Link)
    (k : Key) (receiver : Objects.Value) : ObjectId → Nat → Code S Q R Objects.Value
  | _,0 => .blocked "exhausted proxy traversal"
  | i,n+1 => .read fun h =>
    match link h i with
    | .ordinary => m.direct k receiver i
    | .revoked => .done .typeError
    | .live target handler =>
      if link h target = .ordinary then m.single link k receiver i
      else ObjectEffect.next (m.lookup handler) fun
        | none => m.layer link k receiver target n
        | some _ => .blocked "nested trap over a proxy target"

theorem layer_iff (ok : Models sys m ops call) (k recv i n) :
    Implements sys (m.layer ops.link k recv i n)
      (fun h => Objects.Tagging.read ops call k recv h i n) := by
  induction n generalizing i with
  | zero => exact Implements.blocked _
  | succ n ih =>
    intro h answer t
    dsimp only [Reader.layer,Objects.Tagging.read]
    rw [Runs.read_iff]
    cases ops.link h i with
    | ordinary => exact direct_iff ok k recv i
    | revoked => exact Implements.done _
    | live target handler =>
      dsimp only
      by_cases single : ops.link h target = .ordinary
      · rw [ite_eq_left single,ite_eq_left single]
        exact single_iff ok k recv i
      rw [ite_eq_right single,ite_eq_right single]
      exact @ObjectEffect.chain S Q R (Option ObjectId) Objects.Value sys _
        (fun | none => m.layer ops.link k recv target n
             | some _ => .blocked "nested trap over a proxy target") _
        (fun chosen u => match chosen with
          | none => Objects.Tagging.read ops call k recv u target n
          | some _ => none)
        (ok.lookup handler) (fun
          | none => ih target
          | some _ => Implements.blocked _) h answer t

def Reader.dispatch (m : Reader S Q R) (link : Heap S → ObjectId → Link)
    (i : ObjectId) (k : Key) (recv : Objects.Value) : Code S Q R Objects.Value :=
  .read fun h => m.layer link k recv i h.nodes.length

theorem layered (ok : Models sys m ops call) (i k recv) :
    Implements sys (m.dispatch ops.link i k recv)
      (fun h => Objects.Tagging.dispatch ops call h i k recv) :=
  fun {h _ _} => Runs.read_iff.trans (layer_iff ok k recv i h.nodes.length)

theorem chain_trace {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops call)
    {h t i k recv n result} :
    VM.Trace e (VM.start (m.layer ops.link k recv i n) h) (VM.start (.done result) t) ↔
      Objects.Tagging.Reads ops call k recv h i n (result,t) :=
  VM.execution_iff.trans ((layer_iff ok k recv i n).trans Objects.Tagging.read_iff)

end JsProof.Flow.ProxyEffect
