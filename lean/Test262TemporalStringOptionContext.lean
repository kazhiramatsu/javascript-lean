import Test262TemporalStringOptionObject

/-!
Bind each declaration to a fresh branded object. Aliasing within
a callback reads that same instance after intervening exceptions.
A binary invocation may use either declaration as its receiver.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point Converted Held Created)
open TemporalTypes (Global TypeErrorInfo)
open TemporalOptions (Clean)
open Rounding (Mode)

variable {p : Program} {a b : Point} {out : Output} {arg : Option Point} {m : Mode} {u : Text}
  {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId} {w t v z : World S}
  {strict : Bool} {s : Sample}

variable {args : List V}

inductive Argument (r : Realm) (w : World S) (f : Family) : Option Point → List V → Prop where
  | none : Argument r w f none []
  | period {b j : _} : Held r w b j → b.payload.family = .duration → b.payload.valid = true →
      Argument r w f (some b) [.object j]
  | some {b j : _} : Held r w b j → b.payload.family = f → b.payload.valid = true →
      Argument r w f (some b) [.object j]

structure Bound (r : Realm) (w : World S) (p : Program) (a : Point)
    (arg : Option Point) (i : ObjectId) (args : List V) : Prop where
  self : Held r w a i
  brand : a.payload.family = p.input.family
  admitted : p.test.admits p.input.family
  other : Argument r w p.input.family arg args

theorem Bound.later (h : Bound r w p a arg i args) (ext : w.extendsHeap t) :
    Bound r t p a arg i args := by
  refine ⟨h.self.more ext,h.brand,h.admitted,?_⟩
  cases h.other with
  | none => exact .none
  | period held fam valid => exact .period (held.more ext) fam valid
  | some held fam valid => exact .some (held.more ext) fam valid

theorem Bound.ready (h : Bound r w p a arg i args) : Ready r w p.site.family i := by
  change Ready r w p.input.family i
  rw [← h.brand]
  exact h.self.ready

def Test.unary : Test → Bool
  | .pair .. | .add .. => false
  | _ => true

inductive Setup (r : Realm) (w : World S) (p : Program) :
    Point → Option Point → ObjectId → List V → World S → Prop where
  | single {a i v : _} : p.test.unary = true → Converted p.input a →
      Created r w a i v → Setup r w p a none i [] v
  | add {a b i j second sub exp t v : _} :
      p.test = .add second sub exp → Converted p.input a → Converted second b →
      Created r w a i t → Created r t b j v → i ≠ j →
      Setup r w p a (some b) i [.object j] v
  | pair {a b i j second first since xs t v : _} :
      p.test = .pair second first since xs → Converted p.input a → Converted second b →
      Created r w a i t → Created r t b j v → i ≠ j →
      Setup r w p (choose first a b) (some (choose first b a))
        (if first then i else j) [.object (if first then j else i)] v

theorem setup (r : Realm) (w : World S) (h : Computes p m u a arg out) :
    ∃ i args t, Setup r w p a arg i args t ∧ Bound r t p a arg i args ∧ w.extendsHeap t := by
  have allowed := h.admits
  cases h with
  | change eq init _ | round eq init _ _ | display eq init _ _ _ _ | period eq init _ _ | total eq init _ =>
    obtain ⟨_,_,made,held,ext⟩ := TemporalRound.create r w init.valid
    exact ⟨_,_,_,.single (by rw [eq]; rfl) init made,⟨held,init.family,allowed,.none⟩,ext⟩
  | add eq a b result =>
    obtain ⟨i,t,left,hx,wt⟩ := TemporalRound.create r w a.valid
    obtain ⟨j,v,right,hy,tv⟩ := TemporalRound.create r t b.valid
    have apart : i ≠ j := by
      intro same
      have old := left.2.2.2.1
      rw [same,right.2.2.1] at old
      cases old
    exact ⟨_,_,_,.add eq a b left right apart,
      ⟨hx.more tv,a.family,allowed,.period hy result.argument b.valid⟩,World.append wt tv⟩
  | @pair x y second first since xs d eq a b _ _ family _ =>
    obtain ⟨i,t,left,hx,wt⟩ := TemporalRound.create r w a.valid
    obtain ⟨j,v,right,hy,tv⟩ := TemporalRound.create r t b.valid
    have apart : i ≠ j := by
      intro same
      have old := left.2.2.2.1
      rw [same,right.2.2.1] at old
      cases old
    refine ⟨_,_,_,.pair eq a b left right apart,?_,World.append wt tv⟩
    cases first
    · exact ⟨hy,family.symm,allowed,.some (hx.more tv) a.family a.valid⟩
    · exact ⟨hx.more tv,a.family,allowed,.some hy family.symm b.valid⟩

inductive Operand (r : Realm) (w : World S) : Option Point → World S → Prop where
  | none : Operand r w none w
  | copy {b t : _} : TemporalDelta.operand r w b t → Operand r w (some b) t

theorem operand {f} (h : Argument r w f arg args) :
    ∃ t, Operand r w arg t ∧ w.extendsHeap t := by
  cases h with
  | none => exact ⟨w,.none,World.unchanged _⟩
  | some _ _ valid | period _ _ valid =>
    obtain ⟨i,t,made,held,pres⟩ := TemporalRound.create r w valid
    exact ⟨t,.copy ⟨i,made,held⟩,pres⟩

end JsProof.Test262.TemporalStringOption
