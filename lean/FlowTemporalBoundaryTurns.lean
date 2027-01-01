import FlowTemporalBoundaryCycle

/-!
A prefix has no closing next. A full traversal performs it exactly once.
The loop variable is assigned from the iterator result before the body,
and both the lexical environment and the Temporal heap follow the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Action Turns ForOf)

abbrev Body (α S : Type) := Entry α → Env → Env → Plan S

def Implements (act : Body α S) (old : Action α S) : Prop :=
  ∀ row e w a g u b, Pass (act row e g) w a u b ↔ old row e w a g u b

def turns (strict : Bool) (r : Host) (i : ObjectId) (name : Key) (act : Body α S)
    (finish : Bool) : Nat → List (Entry α) → Env → Env → Plan S
  | n,[],e,g => before (fun _ _ => g = e) (if finish then next r i n none else skip)
  | n,x::xs,e,g => seq (next r i n (some x.cell)) <|
      choose fun f => before (fun _ _ => Assigns strict e name x.cell f) <|
        choose fun h =>
          seq (act x f h) (turns strict r i name act finish (n+1) xs h g)

def loop (strict : Bool) (r : Host) (i : ObjectId) (name : Key) (act : Body α S)
    (xs : List (Entry α)) (e g : Env) : Plan S :=
  seq (start r i) (turns strict r i name act true 0 xs e g)

variable {act : Body α S} {old : Action α S} {name : Key}
  {x : Entry α} {ls rs : List (Entry α)} {finish : Bool}

theorem turn :
    Pass (turns strict r i name act finish k (x::ls) e g) w a t b ↔
    ∃ m f h u l, TemporalBoundary.Dense.Yield r i k w x.cell m ∧
      TemporalChain.Write strict e name x.cell f ∧ Pass (act x f h) m a u l ∧
      Pass (turns strict r i name act finish (k+1) ls h g) u l t b := by
  rw [turns,seq_iff]
  constructor
  · rintro ⟨m,c,first,rest⟩
    obtain ⟨read,rfl⟩ := yield_iff.mp first
    obtain ⟨f,rest⟩ := choose_iff.mp rest
    obtain ⟨assign,rest⟩ := before_iff.mp rest
    obtain ⟨h,rest⟩ := choose_iff.mp rest
    obtain ⟨u,l,one,tail⟩ := seq_iff.mp rest
    exact ⟨m,f,h,u,l,read,assigns_iff.mp assign,one,tail⟩
  · rintro ⟨m,f,h,u,l,read,assign,one,tail⟩
    exact ⟨m,_,yield_iff.mpr ⟨read,rfl⟩,choose_iff.mpr ⟨f,
      before_iff.mpr ⟨assigns_iff.mpr assign,choose_iff.mpr
        ⟨h,seq_iff.mpr ⟨u,l,one,tail⟩⟩⟩⟩⟩

theorem turns_iff (ok : Implements act old) :
    Pass (turns strict r i name act true k ls e g) w a t b ↔
      Turns strict r i name old k ls e w a g t b := by
  induction ls generalizing k e w a with
  | nil =>
    rw [turns,before_iff,ite_eq_left rfl,stop_iff]
    constructor
    · rintro ⟨rfl,done,rfl⟩; exact .endOf done
    · intro h; cases h with | endOf done => exact ⟨rfl,done,rfl⟩
  | cons x xs ih =>
    rw [turn]
    constructor
    · rintro ⟨_,_,_,_,_,read,write,one,tail⟩
      exact .more read write ((ok _ _ _ _ _ _ _).mp one) (ih.mp tail)
    · intro run
      cases run with
      | more read write one tail =>
        exact ⟨_,_,_,_,_,read,write,(ok _ _ _ _ _ _ _).mpr one,ih.mpr tail⟩

theorem loop_iff (ok : Implements act old) :
    Pass (loop strict r i name act ls e g) w a t b ↔
    ForOf strict r i name old ls e w a g t b := by
  rw [loop,seq_iff]
  constructor
  · rintro ⟨m,l,first,last⟩
    obtain ⟨opened,rfl⟩ := start_iff.mp first
    exact ⟨m,opened,(turns_iff ok).mp last⟩
  · rintro ⟨m,opened,last⟩
    exact ⟨m,_,start_iff.mpr ⟨opened,rfl⟩,(turns_iff ok).mpr last⟩

theorem turns_append :
    Pass (turns strict r i name act finish k (ls ++ rs) e g) w a t b ↔
      ∃ f m l, Pass (turns strict r i name act false k ls e f) w a m l ∧
        Pass (turns strict r i name act finish (k + ls.length) rs f g) m l t b := by
  induction ls generalizing k w a e with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    constructor
    · exact fun ran => ⟨e,w,a,before_iff.mpr ⟨rfl,skip_iff.mpr ⟨rfl,rfl⟩⟩,ran⟩
    · rintro ⟨f,m,l,first,last⟩
      rw [turns,before_iff,ite_eq_right Bool.false_ne_true,skip_iff] at first
      obtain ⟨rfl,rfl,rfl⟩ := first
      exact last
  | cons x xs ih =>
    rw [List.cons_append,turn,List.length_cons,Nat.add_succ k xs.length,← Nat.succ_add k xs.length]
    constructor
    · rintro ⟨m,f,h,u,l,read,assign,one,tail⟩
      obtain ⟨z,s,d,pre,post⟩ := ih.mp tail
      exact ⟨z,s,d,turn.mpr ⟨m,f,h,u,l,read,assign,one,pre⟩,post⟩
    · rintro ⟨z,s,d,pre,post⟩
      obtain ⟨m,f,h,u,l,read,assign,one,tail⟩ := turn.mp pre
      exact ⟨m,f,h,u,l,read,assign,one,ih.mpr ⟨z,s,d,tail,post⟩⟩

end JsProof.Test262.TemporalBoundaryComposition
