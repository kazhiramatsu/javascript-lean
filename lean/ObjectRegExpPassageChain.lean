import ObjectRegExpPassageTrace
import ObjectStringConversion

/-! Replay certificates store offsets and hit counts. All effects
of a cross-boundary match follow from the actual matcher result.
No caller-supplied count is trusted. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPassage
open Values (Text)
open RegExpCore (Code)
open ArraySearch (limit)

def join : List Text → Text
  | [] => []
  | b::bs => b ++ join bs

structure Marker where
  start : Nat := 0
  skip : Nat := 0
  hits : Nat := 0
  deriving Lean.ToExpr, Repr

def advance (p : Code) (r : Marker) (b : Text) (later : Text) : Option Marker := do
  guard (b.all fun u => decide (u < 65536))
  let (skip,n) ← scan p later r.start r.skip b
  return ⟨r.start+b.length,skip,r.hits+n⟩

def endAt (p : Code) (r : Marker) : Bool :=
  decide (r.start ≤ limit ∧ r.skip = 0) && (tryAt p r.start []).isNone

inductive Flow (p : Code) : Marker → List Text → Marker → Prop
  | endAt : endAt p r = true → Flow p r [] r
  | next : advance p r b (join bs) = some t → Flow p t bs u → Flow p r (b::bs) u

def compute (p : Code) : Marker → List Text → Option Marker
  | r,[] => if endAt p r then some r else none
  | r,b::bs => do
    let t ← advance p r b (join bs)
    compute p t bs

variable {p : Code} {r t : Marker} {bs : List Text}

theorem checked (result : compute p r bs = some t) : Flow p r bs t := by
  induction bs generalizing r with
  | nil =>
    rw [compute] at result
    split at result
    next ok => cases result;exact .endAt ok
    next => cases result
  | cons b bs ih =>
    rw [compute] at result
    obtain ⟨_,here,next⟩ := Assign.bind_some_iff.mp result
    exact .next here (ih next)

theorem certified (c : Flow p r bs t) :
    r.start + (join bs).length ≤ limit ∧ (join bs).all (fun u => decide (u < 65536)) = true ∧
      ∃ n, r.hits + n = t.hits ∧ Walk p (r.start+r.skip) ((join bs).drop r.skip) n := by
  induction c with
  | @endAt r ok =>
    obtain ⟨valid,stop⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨room,endPos⟩ := of_decide_eq_true valid
    refine ⟨room,rfl,0,rfl,?_⟩
    rw [endPos]
    have final := same_attempt (s := []) p r.start (Nat.zero_le _)
    exact .done (final.symm.trans (Option.isNone_iff_eq_none.mp stop))
  | @next r b bs mid last ok _ ih =>
    obtain ⟨size,allowed,n,hits,walk⟩ := ih
    rw [advance] at ok
    obtain ⟨_,chars,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨skip,count⟩,step,done⟩ := Assign.bind_some_iff.mp next
    cases done
    dsimp only at size hits walk
    have room := Nat.le_trans (Nat.le_add_left _ r.start)
      (show r.start + (b ++ join bs).length ≤ limit by
        rw [List.length_append,← Nat.add_assoc];exact size)
    rw [join,List.length_append,← Nat.add_assoc,List.all_append,allowed]
    refine ⟨size,?_,count+n,by rw [← Nat.add_assoc];exact hits,segment room step walk⟩
    cases valid : b.all (fun u => decide (u < 65536)) with
    | true => rfl
    | false => rw [valid] at chars;cases chars

theorem full (global : p.global = true) (free : p.sticky = false) (c : Flow p {} bs t) :
    Strings.allowed (join bs) = true ∧ t.hits ≤ (join bs).length ∧ Trace p (join bs) 0 t.hits := by
  obtain ⟨size,valid,n,hits,walk⟩ := certified c
  change 0 + (join bs).length ≤ limit at size
  change 0 + n = t.hits at hits
  rw [Nat.zero_add] at size hits
  rw [← hits]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨valid,decide_eq_true size⟩,walk.bound,
    complete size (Nat.zero_le _) global free walk⟩

end JsProof.Objects.RegExpPassage
