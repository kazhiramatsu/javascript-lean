import Test262Uint8LimitStep

/-!
Reuse one physical buffer across the nested loops. Optional fills reset all bytes. Backend writes preserve every unrelated address. The trace accounts for every observation, including the retained state after a rejected input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Limit
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open Uint8Decode (Request Called)

section
variable {id : Nat} {le : Bool} {h k t : Bytes} {xs : List Nat} {cmd : Command}

theorem zero_octets (n : Nat) : Octets (List.replicate n 0) := by
  induction n with
  | zero => exact fun _ no => nomatch no
  | succ n ih => rw [List.replicate_succ];exact octets_cons.mpr ⟨by decide,ih⟩

def Clear (id : Nat) (h : Bytes) (cmd : Command) (xs : List Nat) (k : Bytes) :=
  if cmd.clear then paint id 0 (List.replicate xs.length 0) h = some k else h = k

def Frame (id n : Nat) (h t : Bytes) :=
  ∀ other j, other ≠ id ∨ n ≤ j → t other j = h other j

theorem frame (ok : paint id 0 ys h = some t) (fit : ys.length ≤ n) : Frame id n h t := by
  intro other j outside
  apply not_touched (paint_sound ok true)
  rcases outside with away | past
  · exact .inl away
  · exact .inr (.inr (by rw [Nat.zero_add];exact Nat.le_trans fit past))

theorem reset (start : Points id le h 0 xs) (cmd : Command) :
    ∃ k, Clear id h cmd xs k ∧ Points id le k 0 (cmd.pre xs) ∧ Frame id xs.length h k := by
  rw [Command.pre]
  by_cases fill : cmd.clear = true
  · obtain ⟨k,write⟩ := paint_total id 0 h (zero_octets xs.length)
    rw [ite_eq_left fill]
    exact ⟨k,by rw [Clear,ite_eq_left fill];exact write,
      painted (paint_sound write le) (zero_octets _),
      frame write (Nat.le_of_eq List.length_replicate)⟩
  · rw [ite_eq_right fill]
    exact ⟨h,by rw [Clear,ite_eq_right fill],start,fun _ _ _ => rfl⟩

structure Physical (id : Nat) (le : Bool) (h : Bytes) (xs : List Nat) (cmd : Command)
    (k : Bytes) (r : Decoded) (t : Bytes) : Prop where
  pre : Points id le h 0 xs
  reset : Clear id h cmd xs k
  ready : Points id le k 0 (cmd.pre xs)
  step : Transfer cmd xs r
  writes : paint id 0 r.bytes k = some t
  post : Points id le t 0 (cmd.post xs)
  outside : Frame id xs.length h t

theorem Checked.physical (ok : Checked cmd xs) (start : Points id le h 0 xs) :
    ∃ k r t, Physical id le h xs cmd k r t := by
  obtain ⟨k,cleared,pre,old⟩ := reset start cmd
  obtain ⟨r,step⟩ := ok.transfer
  have copy := step
  obtain ⟨_,_,_,run,_,_,final⟩ := copy
  have legal := run.bounded
  obtain ⟨t,wrote⟩ := paint_total id 0 k legal.octets
  have fit : r.bytes.length ≤ (cmd.pre xs).length := legal.writes
  refine ⟨k,r,t,start,cleared,pre,step,wrote,?_,?_⟩
  · have view : Points id le k 0 (cmd.pre xs ++ []) := by rw [List.append_nil];exact pre
    have hit := Points.replace (view := cmd.pre xs) view (paint_sound wrote le) legal.octets fit
    rw [List.append_nil] at hit
    rw [final]
    exact hit
  · rw [Command.pre_length] at fit
    intro other j outside
    exact (frame wrote fit other j outside).trans (old other j outside)

end

inductive Chain : List Nat → List Command → List Nat → Prop where
  | nil : Chain xs [] xs
  | next : Checked cmd xs → Chain (cmd.post xs) tail ys → Chain xs (cmd::tail) ys

inductive Execution (id : Nat) (le : Bool) :
    Bytes → List Nat → List Command → Bytes → List Nat → Prop where
  | nil : Points id le h 0 xs → Execution id le h xs [] h xs
  | next : Physical id le h xs cmd k r t → Execution id le t (cmd.post xs) tail u ys →
      Execution id le h xs (cmd::tail) u ys

theorem Chain.execute {id : Nat} (ok : Chain xs cmds ys) (start : Points id le h 0 xs) :
    ∃ t, Execution id le h xs cmds t ys ∧ Frame id xs.length h t ∧
      Points id le t 0 ys ∧ xs.length = ys.length := by
  induction ok generalizing h with
  | nil => exact ⟨h,.nil start,fun _ _ _ => rfl,start,rfl⟩
  | next step _ ih =>
    obtain ⟨_,_,t,first⟩ := step.physical start
    obtain ⟨u,tail,frame,last,length⟩ := ih first.post
    rw [step.length] at frame length
    exact ⟨u,.next first tail,fun i j away =>
      (frame i j away).trans (first.outside i j away),last,length⟩

end JsProof.Test262.Uint8Limit
