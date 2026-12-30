import ObjectIntlDurationPatternCells

/-!
A ListFormat result need not preserve the input order in every locale. Restrict the claim to the observed element order, allowing arbitrary literals. Prove that the restriction is necessary with a counterexample using reversed placeholders.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Cells
open Values (Text)

def elements : ListParts.Parts → List Text
  | [] => []
  | .literal _::ps => elements ps
  | .element t::ps => t::elements ps

def visible (ps : ListParts.Parts) := (ps.map ListParts.Part.value).flatten

theorem agrees {xs ps out} (ordered : elements ps = xs.map render)
    (trace : Consumed xs ps out) : render out = visible ps := by
  induction trace with
  | done => rfl
  | separator _ ih =>
    rw [render,List.flatMap_cons]
    exact congrArg (_ ++ ·) (ih ordered)
  | @element xs ps out x s _ ih =>
    rw [elements,List.map_cons,List.cons.injEq] at ordered
    rw [render,List.flatMap_append]
    change render x ++ render out = s ++ visible ps
    rw [ordered.1,ih ordered.2]

def direct (d : Data) (p : Plan) :=
  ListParts.format (d.patterns p.style) ((buckets (env d) p).map render)

def InOrder (d : Data) (p : Plan) :=
  elements (list (env d) p) = (buckets (env d) p).map render

theorem singleton (d : Data) (style : Styles.Form) (g : Group) : InOrder d ⟨style,[g]⟩ := rfl

theorem one (d : Data) (style : Styles.Form) (n : NumberCall) :
    direct d ⟨style,[[.number n]]⟩ = (d.partition (canonical n)).flatMap NumberPart.value := by
  change render ([Piece.number n].flatMap (write (env d))) ++ [] = _
  rw [List.append_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,write,render]
  dsimp only [env,Function.comp]
  induction (d.partition (canonical n)) with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]

-- Avoid the dependent transports in the generated DecidableEq of nested
-- arrays of decimal digit records. Each successful branch yields ordinary
-- equality, so the renderer has no dependence on a particular encoding.
def pairs {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [],[] => true
  | x::xs,y::ys => f x y && pairs f xs ys
  | _,_ => false

theorem pairs_eq {α : Type} {f : α → α → Bool}
    (done : ∀ {x y}, f x y = true → x = y) {xs ys : List α}
    (ok : pairs f xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases ok <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases ok
    | cons y ys =>
      rw [pairs,Bool.and_eq_true] at ok
      rw [done ok.1,ih ok.2]

def units (a b : Text) := pairs (fun x y => decide (x=y)) a b

theorem units_eq {a b} : units a b = true → a = b :=
  pairs_eq (fun h => of_decide_eq_true h)

def same (a b : Call) :=
  decide (a.amount = b.amount) && decide (a.standalone = b.standalone) &&
  decide (a.unitPrecision = b.unitPrecision) && units a.body.whole b.body.whole &&
  units a.body.fraction b.body.fraction

theorem same_eq {a b} (ok : same a b = true) : a = b := by
  rw [same,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨e,f⟩,g⟩,w⟩,r⟩ := ok
  obtain ⟨a,b0,c,⟨d,t⟩⟩ := a
  obtain ⟨x,y,z,⟨u,v⟩⟩ := b
  have a1 : a = x := of_decide_eq_true e
  have b1 : b0 = y := of_decide_eq_true f
  have c1 : c = z := of_decide_eq_true g
  have d1 : d = u := units_eq w
  have t1 : t = v := units_eq r
  rw [a1,b1,c1,d1,t1]

def equal : Token → Token → Bool
  | .literal a,.literal b => units a b
  | .number k x,.number j y => units k j && same x y
  | _,_ => false

theorem equal_eq {a b} (ok : equal a b = true) : a = b := by
  cases a <;> cases b
  · exact congrArg _ (units_eq ok)
  · cases ok
  · cases ok
  · rw [equal,Bool.and_eq_true] at ok
    rw [units_eq ok.1,same_eq ok.2]

def equivalent (p q : Plan) :=
  ready p && ready q && decide (p.style = q.style) && pairs (pairs equal) (view p) (view q)

structure Comparable (p q : Plan) : Prop where
  native : Ready p
  external : Ready q
  style : p.style = q.style
  parts : ∀ d, buckets (env d) p = buckets (env d) q
  result : ∀ d, InOrder d q → render (Spec.parts (env d) p) = direct d q

theorem compared {p q} (yes : equivalent p q = true) : Comparable p q := by
  rw [equivalent,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨a,b⟩,s⟩,views⟩ := yes
  have v : view p = view q := pairs_eq (pairs_eq equal_eq) views
  have equal (d : Data) : buckets (env d) p = buckets (env d) q := by
    rw [issued,issued,v]
  refine ⟨prepared a,prepared b,s,equal,?_⟩
  intro d order
  have same : list (env d) p = list (env d) q := by rw [list,list,equal,s]
  have ordered : InOrder d p := by rw [InOrder,same,equal];exact order
  rw [agrees ordered (expansion (env d) p).1,same]
  rfl

theorem reversal :
    let xs := [[literal [65]],[literal [66]]]
    let ps := ListParts.parts (fun _ _ _ => {reverse:=true}) true (xs.map render)
    Consumed xs ps (index xs 0 ps) ∧ render (index xs 0 ps) ≠ visible ps := by
  exact ⟨.element (.element .done),by decide⟩

end Cells

end JsProof.Objects.Intl.Duration.Render
