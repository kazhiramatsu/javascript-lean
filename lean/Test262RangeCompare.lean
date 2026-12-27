import Test262RangeRealm

/-! The pinned assert.js compares lengths in expected-then-actual order
with strict equality. Each iteration rereads the actual length and reads
the expected element before the actual element, using SameValue for the
elements. The old compareArray.js include contains no executable code. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RangeScripts

open Objects

def load (h : Realm) (i : ObjectId) (k : Key) : Option (V × Realm) := do
  let (.normal value,t) ← SearchEffects.getProperty h i k | none
  return (value,t)

theorem loading {h t : Realm} {i : ObjectId} {k : Key} {v : V}
    (hit : load h i k = some (v,t)) :
    Get SearchEffects.total h i k (.object i) h.nodes.length (.normal v,t) := by
  obtain ⟨⟨reply,after⟩,seen,done⟩ := Assign.bind_some_iff.mp hit
  cases reply with
  | normal => cases done; exact SearchEffects.get_sound seen
  | _ => cases done

namespace Compare

def lengths (h : Realm) (actual expected : ObjectId) : Option Realm := do
  let (b,t) ← load h expected Assign.lengthKey
  let (a,u) ← load t actual Assign.lengthKey
  if ArrayScripts.strict b a then some u else none

def inspect (h : Realm) (actual expected : ObjectId) (k : Nat) : Option (Bool × Realm) := do
  let (.primitive (.number n),t) ← load h actual Assign.lengthKey | none
  let size ← SearchScripts.naturalIndex n
  if size ≤ k then return (false,t)
  let (b,u) ← load t expected (Assign.indexKey k)
  let (a,v) ← load u actual (Assign.indexKey k)
  if Properties.same b a then some (true,v) else none

def loop (actual expected : ObjectId) (h : Realm) (k : Nat) : Nat → Option Realm
  | 0 => do
    let (false,t) ← inspect h actual expected k | none
    return t
  | fuel+1 => do
    let (more,t) ← inspect h actual expected k
    if more then loop actual expected t (k+1) fuel else some t

def check (h : Realm) (actual expected : ObjectId) (fuel : Nat) : Option Realm :=
  (lengths h actual expected).bind fun t => loop actual expected t 0 fuel

inductive Visits (actual expected : ObjectId) : Realm → Nat → Realm → Nat → Prop where
  | stop : inspect h actual expected k = some (false,t) → Visits actual expected h k t 0
  | more : inspect h actual expected k = some (true,t) → Visits actual expected t (k+1) u n →
      Visits actual expected h k u (n+1)

variable {h t u : Realm} {i j k n fuel : Nat}

theorem lengths_iff : lengths h i j = some t ↔
    ∃ x y next, load h j Assign.lengthKey = some (x,next) ∧
      load next i Assign.lengthKey = some (y,t) ∧ ArrayScripts.strict x y = true := by
  constructor
  · intro ok
    obtain ⟨⟨x,next⟩,right,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨y,last⟩,left,done⟩ := Assign.bind_some_iff.mp tail
    dsimp only at done
    split at done
    · next same => cases done; exact ⟨x,y,next,right,left,same⟩
    · cases done
  · rintro ⟨x,y,next,right,left,same⟩
    exact Assign.bind_some_iff.mpr ⟨_,right,Assign.bind_some_iff.mpr ⟨_,left,ite_eq_left same⟩⟩

theorem next_pair (ok : inspect h i j k = some (true,u)) :
    ∃ n size x first second, load h i Assign.lengthKey = some (.primitive (.number n),first) ∧
      SearchScripts.naturalIndex n = some size ∧ k < size ∧
      load first j (Assign.indexKey k) = some (x,second) ∧
      load second i (Assign.indexKey k) = some (x,u) := by
  obtain ⟨⟨value,first⟩,len,rest⟩ := Assign.bind_some_iff.mp ok
  cases value with
  | primitive d =>
    cases d with
    | number r =>
      obtain ⟨size,converted,after⟩ := Assign.bind_some_iff.mp rest
      dsimp only at after
      split at after
      · cases after
      · next earlier =>
        obtain ⟨⟨x,second⟩,right,tail⟩ := Assign.bind_some_iff.mp after
        obtain ⟨⟨y,final⟩,left,done⟩ := Assign.bind_some_iff.mp tail
        dsimp only at done
        split at done
        · next same =>
          cases done
          have equal : x = y := (Properties.same_iff _ _).mp same
          subst y
          exact ⟨r,size,x,first,second,len,converted,Nat.lt_of_not_ge earlier,right,left⟩
        · cases done
    | _ => cases rest
  | _ => cases rest

theorem Visits.complete (seen : Visits i j h k t n) (room : n ≤ fuel) :
    loop i j h k fuel = some t := by
  induction seen generalizing fuel with
  | stop endAt => cases fuel <;> rw [loop,endAt] <;> rfl
  | more next _ ih =>
    cases fuel with
    | zero => cases room
    | succ fuel =>
      rw [loop,next]
      exact ih (Nat.le_of_succ_le_succ room)

theorem loop_iff : loop i j h k fuel = some t ↔ ∃ n, Visits i j h k t n ∧ n ≤ fuel := by
  refine ⟨?_,fun ⟨_,seen,le⟩ => seen.complete le⟩
  intro ok
  induction fuel generalizing h k with
  | zero =>
    obtain ⟨⟨more,next⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
    cases more with
    | true => cases tail
    | false => cases tail; exact ⟨0,.stop hit,Nat.zero_le _⟩
  | succ fuel ih =>
    obtain ⟨⟨more,next⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
    cases more with
    | false => cases tail; exact ⟨0,.stop hit,Nat.zero_le _⟩
    | true =>
      obtain ⟨len,rest,le⟩ := ih (h := next) (k := k+1) tail
      exact ⟨len+1,.more hit rest,Nat.succ_le_succ le⟩

theorem Visits.deterministic {m : Nat} (a : Visits i j h k t n)
    (b : Visits i j h k u m) : t = u :=
  Option.some.inj ((a.complete (Nat.le_add_right _ m)).symm.trans
    (b.complete (Nat.le_add_left _ n)))

def Compared (h : Realm) (i j fuel : Nat) (t : Realm) : Prop :=
  ∃ ready, lengths h i j = some ready ∧ ∃ n, Visits i j ready 0 t n ∧ n ≤ fuel

theorem check_iff : check h i j fuel = some t ↔ Compared h i j fuel t := by
  rw [check,Assign.bind_some_iff]
  exact ⟨fun ⟨r,same,done⟩ => ⟨r,same,loop_iff.mp done⟩,
    fun ⟨r,same,seen⟩ => ⟨r,same,loop_iff.mpr seen⟩⟩

end Compare
end JsProof.Test262.RangeScripts
