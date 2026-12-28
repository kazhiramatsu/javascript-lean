import Test262ThrowArrayProbe

/-!
Nonempty counted ranges with a checked subtraction offset. Each success entails an exact number of comparisons and exposes both Get derivations at every index in the range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowArray
open GeneratorMeta (unpack repack)

def Window.run (w : Window) (caught : Nat) (n : Names) (s : State) : Option State := do
  guard w.good
  walk caught (n.index w.second) w.offset (w.stop-w.start) {s with index := w.start}

def Window.Read (w : Window) (caught : Nat) (n : Names) (s t : State) :=
  w.good ∧ Scan caught (n.index w.second) w.offset (w.stop-w.start)
    {s with index := w.start} t

theorem window_iff {w : Window} {i n s t} : w.run i n s = some t ↔ w.Read i n s t := by
  constructor
  · intro ok
    obtain ⟨_,good,steps⟩ := unpack ok
    unfold guard at good
    split at good
    · exact ⟨by assumption,walk_iff.mp steps⟩
    · cases good
  · rintro ⟨good,steps⟩
    refine repack (x := ()) ?_ (walk_iff.mpr steps)
    unfold guard;rw [ite_eq_left good];rfl

theorem Window.Read.post {w : Window} {i n s t} (ok : w.Read i n s t) :
    t.index = w.stop ∧ t.probes = s.probes + (w.stop - w.start) ∧ s.probes < t.probes := by
  obtain ⟨⟨lt,_,_⟩,steps⟩ := ok
  obtain ⟨hi,hp⟩ := steps.counts
  exact ⟨hi.trans (Nat.add_sub_of_le (Nat.le_of_lt lt)),hp,
    hp.symm ▸ Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt lt)⟩

theorem Window.Read.observed {w : Window} {i n s t} (ok : w.Read i n s t)
    (j : Nat) (within : j < w.stop-w.start) :
    ∃ h x u v,
      Objects.Get SearchEffects.total h i (Objects.Assign.indexKey (w.start+j))
        (.object i) h.nodes.length (.normal (str x),u) ∧
      Objects.Get SearchEffects.total u (n.index w.second)
        (Objects.Assign.indexKey (w.start+j-w.offset)) (.object (n.index w.second))
        u.nodes.length (.normal (str x),v) := by
  obtain ⟨p,q,index,ok⟩ := ok.2.each j within
  obtain ⟨x,u,first,second⟩ := ok.paired
  rw [index] at first second
  exact ⟨_,x,u,_,first,second⟩

inductive Windows (i : Nat) (n : Names) : List Window → State → State → Prop
  | nil : Windows i n [] s s
  | cons : Window.Read w i n s u → Windows i n ws u t → Windows i n (w :: ws) s t

def ranges (i : Nat) (n : Names) : List Window → State → Option State
  | [],s => some s
  | w :: ws,s => do
    let t ← w.run i n s
    ranges i n ws t

theorem ranges_iff {i n ws s t} :
    ranges i n ws s = some t ↔ Windows i n ws s t := by
  constructor
  · induction ws generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons w ws ih =>
      rw [ranges]
      intro ok
      obtain ⟨u,one,next⟩ := unpack ok
      exact .cons (window_iff.mp one) (ih next)
  · intro ok
    induction ok with
    | nil => rfl
    | cons one _ ih => rw [ranges];exact repack (window_iff.mpr one) ih

def width : List Window → Nat
  | [] => 0
  | w :: ws => w.stop - w.start + width ws

theorem Windows.exact {i n ws s t} (ok : Windows i n ws s t) :
    t.probes = s.probes + width ws := by
  induction ok with
  | nil => rfl
  | cons one _ ih =>
    rw [ih,one.post.2.1,Nat.add_assoc,width]

theorem Windows.progress {i n w ws s t} (ok : Windows i n (w :: ws) s t) :
    s.probes < t.probes := by
  cases ok with
  | cons one rest =>
    rw [rest.exact]
    exact Nat.lt_of_lt_of_le one.post.2.2 (Nat.le_add_right _ _)

end JsProof.Test262.ThrowArray
