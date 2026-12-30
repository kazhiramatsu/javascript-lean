import Test262TemporalPrimitiveOptionsCall

/-!
Construct named receivers once in source order even when the call
uses the second as receiver. The mixed year-month table stores a
fields object, a string and a branded instance in distinct slots.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrimitiveOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalTypes (TypeErrorInfo Global Clean Bag Stored Sample Attempt Context Available Walk)
open TemporalInvalid (Site New)
open TemporalTypes (wrong parameter)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u : World S} {f : Family}
  {i j a : ObjectId} {b : Bag} {p : Program} {s : Site} {x : V} {l : List V}
  {z : Text} {o : Option ISO.Reading} {src : Source} {q : Plan} {d : Operand}

inductive Group where
  | one (arg : Operand)
  | three (id : ObjectId) (xs : Bag) (field : ObjectId) (str : Text) (slot : ObjectId)

inductive Loaded (r : Realm) (s : Site) (w : World S) : Group → Prop where
  | one {arg} : Valid r s w arg → Loaded r s w (.one arg)
  | three {id xs field str slot} :
      Available w id 3 0 [.object field,text str,.object slot] →
      Valid r s w (.bag xs field) → Valid r s w (.formatted str) → Valid r s w (.existing slot) →
      Loaded r s w (.three id xs field str slot)

theorem Loaded.keep {g : Group} (h : Loaded r s w g) (ext : w.extendsHeap t) :
    Loaded r s t g := by
  cases h with
  | one ready => exact .one (ready.keep ext)
  | three items u v p =>
    exact .three (items.later ext) (u.keep ext) (v.keep ext) (p.keep ext)

inductive Setup (strict : Bool) (r : Realm) (s : Site) (w : World S) :
    Plan → ObjectId → Group → World S → Prop where
  | literal {source form id next} :
      Made strict r s.family w source id next →
      Setup strict r s w (.single source form) id (.one (.expression form)) next
  | second {left right i j mid next rev} :
      Made strict r s.family w left i mid → Made strict r s.family mid right j next →
      Setup strict r s w (.pair left right rev) (if rev then j else i)
        (.one (.other (if rev then i else j))) next
  | fields {xs id next} : TemporalTypes.Made r w xs id next →
      Setup strict r s w (.fields xs) 0 (.one (.bag xs id)) next
  | hours {n} : Setup strict r s w (.hours n) 0 (.one (.hours n)) w
  | mixed {xs id input slot str table first mid next} :
      TemporalTypes.Made r w xs id first → New r first input slot mid →
      TemporalTypes.Literal r mid [.object id,text str,.object slot] table next →
      Setup strict r s w (.mixed xs str input) 0 (.three table xs id str slot) next

def Initialized (r : Realm) (s : Site) (w : World S) (i : ObjectId) (g : Group) :=
  (s.op.proto = true → Ready r w s.family i) ∧ Loaded r s w g

theorem Initialized.keep {g : Group} (h : Initialized r s w i g) (ext : w.extendsHeap t) :
    Initialized r s t i g := ⟨fun m => (h.1 m).preserved ext,h.2.keep ext⟩

theorem staticSite (op : s.op = .fromString) (r : Realm) (w : World S) :
    s.op.proto = true → Ready r w s.family 0 := by
  rw [op]
  intro impossible
  cases impossible

theorem setup (strict : Bool) (r : Realm) (w : World S) (ok : q.valid s = true) :
    ∃ i g t, Setup strict r s w q i g t ∧ Initialized r s t i g ∧ w.extendsHeap t := by
  cases q with
  | single src form =>
    obtain ⟨left,ok⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨i,t,made,ready,ext⟩ := make strict r w (src := src) (f := s.family)
      (Bool.and_eq_true_iff.mp left).2
    exact ⟨_,_,_,.literal made,⟨fun _ => ready,.one (.literal ok)⟩,ext⟩
  | pair left right rev =>
    simp only [Plan.valid,Bool.and_eq_true] at ok
    obtain ⟨⟨op,l⟩,rgt⟩ := ok
    obtain ⟨i,t,one,h,ext⟩ := make strict r w l
    obtain ⟨j,u,two,k,more⟩ := make strict r t rgt
    have past := h.preserved more
    refine ⟨_,_,_,.second one two,?_,World.append ext more⟩
    cases rev
    · exact ⟨fun _ => past,.one (.other op k)⟩
    · exact ⟨fun _ => k,.one (.other op past)⟩
  | fields xs =>
    simp only [Plan.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨op,f⟩,allowed⟩,scan⟩ := ok
    obtain ⟨i,t,made,ready,ext⟩ := TemporalTypes.made r w xs
    exact ⟨_,_,_,.fields made,⟨staticSite op _ _,.one (.fields op (.inl f) allowed scan ready)⟩,ext⟩
  | hours n =>
    simp only [Plan.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨op,f⟩,num⟩ := ok
    exact ⟨_,_,_,.hours,⟨staticSite op _ _,.one (.hours op f (Literal.exact_value num))⟩,World.unchanged _⟩
  | mixed xs str input =>
    simp only [Plan.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨op,f⟩,allowed⟩,scan⟩,parsed⟩,good⟩ := ok
    obtain ⟨j,b,obj,stored,add⟩ := TemporalTypes.made r w xs
    obtain ⟨k,m,slot,ready,grow⟩ := TemporalInvalid.new_value r b good
    obtain ⟨a,t,array,seen,more⟩ := TemporalTypes.literal (vs := [.object j,text str,.object k])
      r m (by decide : 3 ≤ Arrays.maxLength)
    have bt := World.append grow more
    cases hit : ISO.convert s.family str with
    | none => rw [hit] at parsed; cases parsed
    | some read =>
      exact ⟨_,_,_,.mixed obj slot array,⟨staticSite op _ _,
        .three seen (.fields op (.inr f) allowed scan (stored.preserved bt))
          (.string op f (ISO.parsed hit)) (.existing op f (ready.preserved more))⟩,World.append add bt⟩

end JsProof.Test262.TemporalPrimitiveOptions
