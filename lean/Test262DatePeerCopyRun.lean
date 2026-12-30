import Test262DatePeerCopyRead

/-! The local mutations persist through the foreign phase. No lookup
of an overridden conversion method is required by the copy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.DatePeerCopy
open Objects Dates
open Dates.FreshCopy (stamp make pair Copied)
open GeneratorMeta (key V)

def localHook (p : Phase) : V := .object (between initial .home p).heap.nodes.length
def foreignStart (p : Phase) := after initial .home p

theorem local_override (p : Phase) : Override (between initial .home p) .home := by
  obtain ⟨absent,fresh,_,_⟩ := (between initial .home p).pushed (fn .home) none
  exact ⟨⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,absent,fresh,
    ⟨rfl,fun _ => set_iff.mpr rfl⟩,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

theorem local_history (p : Phase) (ok : p.ok = true) :
    History initial .home p := by
  rw [Phase.ok,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨first,observed ?_ ok.1.1,local_override p,observed ?_ ok.2⟩
  · exact ⟨⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,
      ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,
      table .home nullValue nullValue,rfl,rfl⟩
  · exact ⟨⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,
      ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,
      table .home nullValue (localHook p),rfl,rfl⟩

theorem peer_writes (p : Phase) : Writes (foreignStart p) .peer :=
  ⟨⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,
    ⟨rfl,fun _ => set_iff.mpr rfl⟩,⟨rfl,fun _ => set_iff.mpr rfl⟩,
    fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

theorem peer_override (p q : Phase) :
    Override (between (foreignStart p) .peer q) .peer := by
  obtain ⟨absent,fresh,_,_⟩ := (between (foreignStart p) .peer q).pushed (fn .home) none
  exact ⟨⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,absent,fresh,
    ⟨rfl,fun _ => set_iff.mpr rfl⟩,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

theorem peer_history (p q : Phase) (ok : q.ok = true) :
    History (foreignStart p) .peer q := by
  rw [Phase.ok,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨peer_writes p,observed ?_ ok.1.1,peer_override p q,observed ?_ ok.2⟩
  all_goals exact ⟨⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,
    ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩,
    table .home nullValue (localHook p),rfl,rfl⟩

def finish (p : Program) := after (foreignStart p.home) .peer p.peer
def peerHook (p : Program) : V :=
  .object (between (foreignStart p.home) .peer p.peer).heap.nodes.length

structure Verified (p : Program) : Prop where
  home : History initial .home p.home
  peer : History (foreignStart p.home) .peer p.peer
  distinct : localHook p.home ≠ peerHook p
  retained : lookup (finish p) Origin.home.proto "valueOf" (localHook p.home)
  installed : lookup (finish p) Origin.peer.proto "valueOf" (peerHook p)

theorem verified (h : check p = true) : Verified p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨local_history p.home a,peer_history p.home p.peer b,
    by change (Objects.Value.object 21 ≠ Objects.Value.object 26);decide,
    fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

end JsProof.Test262.DatePeerCopy
