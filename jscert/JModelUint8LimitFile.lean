import JModelUint8LimitMemory

/-!
The chain threads the decoder's returned image through each command.
Concatenated tables share the intermediate bytes. Every resulting image
admits concrete memory traces in both byte orders from any initial heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8LimitFile
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Test262.Uint8Limit
open Uint8DecodeEntry (separate separate_iff)
open Uint8LimitStep (step step_iff)
open Objects.DataViews (Bytes)
open Objects.Buffers.Move (paint_sound)
open BufferMoveComposition (fill fill_eq)
variable {xs ys : List Nat} {cmds more : List Uint8Limit.Command} {p : Uint8Limit.Program}

def sequence := Flow.Series.compile step

theorem chain_iff : Ends (sequence cmds) xs () ys ↔ Chain xs cmds ys := by
  induction cmds generalizing xs with
  | nil =>
    rw [sequence,AsyncMachine.relation,Flow.Series.empty]
    exact ⟨fun h => h ▸ .nil,fun h => by cases h; rfl⟩
  | cons cmd tail ih =>
    rw [sequence,Flow.Series.compile,ImmutableMachine.next]
    constructor
    · rintro ⟨u,one,rest⟩
      obtain ⟨proof,rfl⟩ := step_iff.mp one
      exact .next proof (ih.mp rest)
    · intro done
      cases done with
      | next first rest => exact ⟨_,step_iff.mpr ⟨first,rfl⟩,ih.mpr rest⟩

theorem appended : Ends (sequence (cmds ++ more)) xs () ys ↔
    ∃ mid, Ends (sequence cmds) xs () mid ∧ Ends (sequence more) mid () ys := by
  rw [sequence,AsyncMachine.relation,Flow.Series.append]
  exact exists_congr fun _ => and_congr AsyncMachine.relation.symm AsyncMachine.relation.symm

def Evidence (p : Uint8Limit.Program) :=
  p.commands.isEmpty = false ∧ ∃ ys, Ends (sequence p.commands) p.start () ys

theorem evidence_iff : Evidence p ↔ Uint8Limit.Runs p :=
  and_congr Iff.rfl (exists_congr fun _ => chain_iff)

theorem actual (run : Ends (sequence p.commands) p.start () ys)
    (id : Nat) (le : Bool) (h : Bytes) :
    ∃ k t, Ends (fill id 0 p.start) h () k ∧
      Uint8LimitMemory.Replay id le k p.start p.commands t ys ∧
      Uint8Limit.Frame id p.size h t ∧ Points id le t 0 ys ∧ ys.length = p.size := by
  have valid : Octets p.start := zero_octets _
  obtain ⟨k,write⟩ := paint_total id 0 h valid
  have fresh := painted (paint_sound write le) valid
  obtain ⟨t,exec,away,last,len⟩ := (chain_iff.mp run).execute fresh
  have size : p.start.length = p.size := List.length_replicate
  rw [size] at away len
  refine ⟨k,t,?_,Uint8LimitMemory.replay_iff.mpr exec,?_,last,len.symm⟩
  · rw [AsyncMachine.relation,Flow.Linear.store_iff,fill_eq]; exact write
  · intro i j disjoint
    exact (away i j disjoint).trans (frame write (Nat.le_of_eq size) i j disjoint)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    Uint8Limit.Pass strict src ↔ Accepted sys s Uint8Limit.lex Uint8Limit.parse
      strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.Uint8LimitFile
