import JModelProxyDelegateList

/-! Both requests in a pair share the first result heap. At an
ordinary endpoint, the bound target prepends its stored argument
and uses its stored receiver, independently of the supplied one. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}
variable {xs : List V}

theorem ordinary (ready : Arrived h "apply") :
    Applied body self args h v t ↔ body h targetId self args = some (.normal v,t) := by
  obtain ⟨u,path⟩ := ready
  have read := stage.mp path
  cases ProxyTransit.route_fixed (ProxyTransit.named_fixed _) _ _ _ read
  exact stage.trans (ProxyCaller.forwarded_call (m:=directCall body) read)

theorem bound (ready : Arrived h "apply") {x} :
    Applied (boundCall x) self args h v t ↔
      sum h baseId (.object contextId) (num x::args) = some (.normal v,t) :=
  ordinary ready

abbrev Invocation := Memory → V → Memory → Prop

def Pair (left right : Invocation) (h : Memory) (xs : List V) :=
  ∃ a u b t, left h a u ∧ right u b t ∧ xs = [a,b]

theorem paired {p q : Memory → Option Returned} {L R : Invocation}
    (first : ∀ {s a t}, L s a t ↔ p s = some (.normal a,t))
    (second : ∀ {s a t}, R s a t ↔ q s = some (.normal a,t)) :
    Pair L R h xs ↔ (do
      let (.normal a,u) ← p h | none
      let (.normal b,_) ← q u | none
      return [a,b]) = some xs := by
  constructor
  · rintro ⟨a,u,b,t,one,two,rfl⟩
    rw [first.mp one]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [second.mp two]
    rfl
  · intro done
    obtain ⟨⟨tag,u⟩,hit,rest⟩ := unpack done
    cases tag with
    | normal a =>
      obtain ⟨⟨last,t⟩,ok,out⟩ := unpack rest
      cases last with
      | normal b =>
        cases out
        exact ⟨a,u,b,t,first.mpr hit,second.mpr ok,rfl⟩
      | _ => cases out
    | _ => cases rest

def OwnBoth (yes no : Values.Text) :=
  Pair (Method own (.object contextId) [.primitive (.text yes)])
    (Reflected own (.object contextId) [.primitive (.text no)])

def BoundBoth (x y z : Nat) :=
  Pair (Applied (boundCall x) .undef [num y])
    (Method (boundCall x) (.object otherId) [num z])

theorem owned {yes no} : OwnBoth yes no h xs ↔ ownership h yes no = some xs :=
  paired (p:=fun s => methodCall own s (.object contextId) [.primitive (.text yes)])
    (q:=fun s => reflect own s (.object contextId) [.primitive (.text no)])
    method reflects

theorem summed {x y z} : BoundBoth x y z h xs ↔ totals h x y z = some xs :=
  paired (p:=fun s => Objects.Proxies.Forward.call (directCall (boundCall x))
      3 s outerId .undef [num y])
    (q:=fun s => methodCall (boundCall x) s (.object otherId) [num z])
    applied method

end JsProof.JSCert.Registered.ProxyDelegated
