import FlowAsyncRejectTurn

/-! Only the bridge from a synchronous iterator looks up return on
    rejection. It runs after the reaction is available and before
    forwarding the same exception to the receiving capability. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRejectComposition
open AsyncDelegate (Frame Client Machine Step Store Turn Moves)
open AsyncReject (Link Listener reason retry)
open AsyncDelegateComposition (World System Code expansion)
open Flow (Runs)

open AsyncReject (Layer Event Forward Cascade)
open AsyncDelegateComposition (pureStep pure_iff)
variable {sys : System} {s t : Machine} {h : Store} {w v : World} {e : Async.Value}
  {link : Link} {links : List Link}

def forward (layer : Layer) (e : Async.Value) : Code Async.Outcome :=
  match layer with
  | .bridge =>
    (pureStep (AsyncReject.returnLookup (fun _ _ _ h => (.typeError,h)))).bind fun
      | (.normal (.primitive .undef),_) => .done (.rejected e)
      | _ => .blocked "unexpected iterator return"
  | _ => .done (.rejected e)

theorem forward_iff {layer : Layer} {out : Async.Outcome} :
    Runs sys (forward layer e) v out w ↔ Forward layer (.rejected e) out ∧ w = v := by
  rw [AsyncReject.forward_iff]
  have same : Runs sys (.done (.rejected e : Async.Outcome)) v out w ↔
      out = .rejected e ∧ w = v := by
    rw [Runs.done_iff]; exact and_congr eq_comm eq_comm
  cases layer with
  | bridge =>
    rw [forward,Runs.bind_iff,AsyncReject.return_absent]
    constructor
    · rintro ⟨_,_,lookup,tail⟩
      obtain ⟨eq,rfl⟩ := pure_iff.mp lookup
      cases eq
      exact same.mp tail
    · exact fun ok => ⟨_,_,pure_iff.mpr ⟨rfl,rfl⟩,same.mpr ok⟩
  | _ => exact same

def relay (e : Async.Value) (k : Link) : Code Unit :=
  peek (k.job e).turn <|
    (forward k.layer e).bind fun out =>
      tick ⟨(k.job e).turn,[.settle k.output out]⟩

theorem relay_iff : Runs sys (relay e link) ⟨h,s,[]⟩ () w ↔
    ∃ u, Moves s (link.job e) u ∧ w = ⟨h,u,[]⟩ := by
  rw [relay,peek_iff,Runs.bind_iff,← tick_iff]
  constructor
  · rintro ⟨_,out,_,act,tail⟩
    obtain ⟨proof,rfl⟩ := forward_iff.mp act
    cases (AsyncReject.forward_iff _ _ _).mp proof
    exact tail
  · intro ok
    have head := (peek_iff.mp (show Runs sys (tick (link.job e)) ⟨h,s,[]⟩ () w from ok)).1
    exact ⟨head,_,_,forward_iff.mpr ⟨(AsyncReject.forward_iff _ _ _).mpr rfl,rfl⟩,ok⟩

def propagate (links : List Link) (e : Async.Value) := Flow.Series.compile (relay e) links

theorem propagate_iff :
    Runs sys (propagate links e) ⟨h,s,[]⟩ () w ↔
      ∃ u, AsyncDelegate.Runs s (AsyncReject.jobs links e) u ∧ w = ⟨h,u,[]⟩ := by
  unfold propagate AsyncReject.jobs
  induction links generalizing s with
  | nil => exact segment_iff (xs := [])
  | cons k ks ih =>
    rw [Flow.Series.cons,List.map_cons]
    constructor
    · rintro ⟨_,first,rest⟩
      obtain ⟨u,one,rfl⟩ := relay_iff.mp first
      obtain ⟨t,tail,post⟩ := ih.mp rest
      exact ⟨t,.next one tail,post⟩
    · rintro ⟨_,run,rfl⟩
      cases run with
      | next one tail => exact ⟨_,relay_iff.mpr ⟨_,one,rfl⟩,ih.mpr ⟨_,tail,rfl⟩⟩

theorem cascade_iff :
    Runs sys (propagate links e) ⟨h,s,[]⟩ () w ↔
      ∃ u steps trace out, Cascade (.rejected e) links steps trace out ∧
        AsyncDelegate.Runs s steps u ∧ w = ⟨h,u,[]⟩ := by
  rw [propagate_iff]
  constructor
  · exact fun ⟨u,run,eq⟩ => ⟨u,_,_,_,AsyncReject.cascade _ _,run,eq⟩
  · rintro ⟨u,steps,trace,out,chain,run,eq⟩
    rw [chain.unique.1] at run
    exact ⟨u,run,eq⟩

theorem propagate_append {more : List Link} :
    Runs sys (propagate (links ++ more) e) v () w ↔
      ∃ mid, Runs sys (propagate links e) v () mid ∧ Runs sys (propagate more e) mid () w :=
  Flow.Series.append

end JsProof.Test262.AsyncRejectComposition
