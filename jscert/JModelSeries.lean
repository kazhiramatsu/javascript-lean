import JModelPipeline

/-!
A profile can describe a call relationally without deciding all of
JavaScript. Its evidence proposes an intermediate store for each label.
Each Flow request must satisfy the actual transition relation on the
live store before it can install the proposed store. The label sequence
is fixed by the program. Erasing the permission checks would lose the
reverse direction, so the theorems below retain every request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Series
open Flow
variable {H L A C : Type} {x : L} {s t : H} {xs ys : List L}
  {step : H → L → H → Prop} {qs : List (L × H)}

def system (edge : H → L → H → Prop) : System H (L × H) Unit where
  expand q := .write q.2 (.done ())
  permit q h := edge h q.1 q.2

def play : List (L × H) → Plan H (L × H) Unit Unit
  | [] => .done ()
  | q :: rest => .request q (fun _ => play rest)

def Path (edge : H → L → H → Prop) (a : H) (input : List L) (b : H) : Prop :=
  ∃ proposed, proposed.map Prod.fst = input ∧ Runs (system edge) (play proposed) a () b

theorem ticket {z : H} :
    Runs (system step) (play ((x,z) :: qs)) s () t ↔
      step s x z ∧ Runs (system step) (play qs) z () t := by
  rw [play,Runs.request_iff]
  constructor
  · rintro ⟨permitted,_,u,install,rest⟩
    have same : z = u := (Runs.done_iff.mp (Runs.write_iff.mp install)).2
    exact ⟨permitted,same.symm ▸ rest⟩
  · exact fun ⟨ok,tail⟩ => ⟨ok,(),z,.write .done,tail⟩

theorem empty : Path step s [] t ↔ s = t := by
  constructor
  · rintro ⟨ps,labels,trace⟩
    cases ps with
    | nil => exact (Runs.done_iff.mp trace).2
    | cons => cases labels
  · rintro rfl
    exact ⟨[],rfl,.done⟩

theorem cons : Path step s (x :: xs) t ↔ ∃ u, step s x u ∧ Path step u xs t := by
  constructor
  · rintro ⟨ps,labels,trace⟩
    cases ps with
    | nil => cases labels
    | cons q rest =>
      obtain ⟨a,u⟩ := q
      obtain ⟨rfl,rfl⟩ := List.cons.inj labels
      obtain ⟨ok,tail⟩ := ticket.mp trace
      exact ⟨u,ok,rest,rfl,tail⟩
  · rintro ⟨u,ok,rest,rfl,tail⟩
    exact ⟨(x,u)::rest,rfl,ticket.mpr ⟨ok,tail⟩⟩

theorem split : Path step s (xs ++ ys) t ↔ ∃ u, Path step s xs u ∧ Path step u ys t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun p => ⟨s,empty.mpr rfl,p⟩
    · rintro ⟨u,h,p⟩
      cases empty.mp h
      exact p
  | cons x rest ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨u,move,more⟩
      obtain ⟨v,first,last⟩ := ih.mp more
      exact ⟨v,cons.mpr ⟨u,move,first⟩,last⟩
    · rintro ⟨v,first,last⟩
      obtain ⟨u,move,more⟩ := cons.mp first
      exact ⟨u,move,ih.mpr ⟨v,more,last⟩⟩

theorem continue_iff {k : Plan H (L × H) Unit A} {a : A} :
    (∃ proposed, proposed.map Prod.fst = xs ∧
      Runs (system step) ((play proposed).bind (fun _ => k)) s a t) ↔
      ∃ u, Path step s xs u ∧ Runs (system step) k u a t := by
  constructor
  · rintro ⟨plan,labels,run⟩
    obtain ⟨_,u,head,tail⟩ := Runs.bind_iff.mp run
    exact ⟨u,⟨plan,labels,head⟩,tail⟩
  · rintro ⟨u,⟨plan,labels,head⟩,tail⟩
    exact ⟨plan,labels,Runs.bind_iff.mpr ⟨(),u,head,tail⟩⟩

def lift (edge : H → L → H → Prop) (a : H × C) (label : L) (b : H × C) : Prop :=
  edge a.1 label b.1 ∧ a.2 = b.2

theorem frame {c d : C} :
    Path (lift step) (s,c) xs (t,d) ↔ Path step s xs t ∧ c = d := by
  induction xs generalizing s c with
  | nil => rw [empty,empty,Prod.mk.injEq]
  | cons x rest ih =>
    rw [cons,cons]
    constructor
    · rintro ⟨⟨u,f⟩,⟨step,kept⟩,tail⟩
      obtain ⟨more,same⟩ := ih.mp tail
      exact ⟨⟨u,step,more⟩,kept.trans same⟩
    · rintro ⟨⟨u,step,tail⟩,rfl⟩
      exact ⟨(u,c),⟨step,rfl⟩,ih.mpr ⟨tail,rfl⟩⟩

/-- Fold a separately defined operational semantics into the plan. -/
theorem by_steps {rel : H → List L → H → Prop}
    (nil : ∀ {a b}, rel a [] b ↔ a = b)
    (more : ∀ {a x rest b}, rel a (x :: rest) b ↔ ∃ z, step a x z ∧ rel z rest b) :
    rel s xs t ↔ Path step s xs t := by
  induction xs generalizing s with
  | nil => exact nil.trans empty.symm
  | cons x rest ih =>
    rw [more,cons]
    exact exists_congr fun _ => and_congr_right fun _ => ih

theorem one : Path step s [x] t ↔ step s x t := by
  rw [cons]
  constructor
  · rintro ⟨u,passed,last⟩
    cases empty.mp last
    exact passed
  · exact fun ok => ⟨t,ok,empty.mpr rfl⟩

theorem file {T P W Q R : Type} {sys : System W Q R} {initial : W}
    {lexer : String → JsProof.Result T} {parser : T → Option P}
    {strict : Bool} {src : String} {before after : P → Prop}
    (same : ∀ p, before p ↔ after p) :
    (∃ ts p, Test262.LexedWith lexer strict src ts ∧ parser ts = some p ∧ before p) ↔
      Accepted sys initial lexer parser strict src after := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun p => and_congr_right fun _ =>
    and_congr_right fun _ => same p

end JsProof.JSCert.Registered.Series
