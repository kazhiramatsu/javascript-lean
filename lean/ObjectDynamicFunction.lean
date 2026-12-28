import ObjectHasInstance

/-! ECMA-262 (2025) §§20.2.1.1 and 20.2.1.1.1. Evaluation of actual
arguments is complete before any ToString conversion for Function.
The common traversal threads state and propagates the first abrupt
completion. An unsupported step stays outside the relation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.DynamicFunction

inductive Flow (E A : Type) where
  | ok (v : A)
  | abrupt (e : E)

abbrev Step (S E A : Type) := Flow E A × S
abbrev Action (S E X A : Type) := S → X → Option (Step S E A)
variable {S E X A : Type}

def push (v : A) : Step S E (List A) → Step S E (List A)
  | (.ok vs,s) => (.ok (v::vs),s)
  | (.abrupt e,s) => (.abrupt e,s)

def visit (step : Action S E X A) : Action S E (List X) (List A)
  | s,[] => some (.ok [],s)
  | s,x::xs => do
    match ← step s x with
    | (.abrupt e,t) => return (.abrupt e,t)
    | (.ok v,t) => return push v (← visit step t xs)

inductive Ordered (step : Action S E X A) : S → List X → Step S E (List A) → Prop where
  | done : Ordered step s [] (.ok [],s)
  | fault : step s x = some (.abrupt e,t) → Ordered step s (x::xs) (.abrupt e,t)
  | next : step s x = some (.ok v,t) → Ordered step t xs out →
      Ordered step s (x::xs) (push v out)

variable {step : Action S E X A} {s t : S} {xs : List X} {out : Step S E (List A)}

theorem visit_iff : visit step s xs = some out ↔ Ordered step s xs out := by
  induction xs generalizing s out with
  | nil =>
    constructor
    · intro yes; cases yes; exact .done
    · intro proof; cases proof; rfl
  | cons x xs ih =>
    rw [visit]
    constructor
    · intro yes
      obtain ⟨⟨r,u⟩,first,rest⟩ := Assign.bind_some_iff.mp yes
      cases r with
      | abrupt => cases rest; exact .fault first
      | ok =>
        obtain ⟨last,ran,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact .next first (ih.mp ran)
    · intro proof
      cases proof with
      | fault first => rw [first]; rfl
      | next first rest =>
        exact Assign.bind_some_iff.mpr ⟨_,first,
          Assign.bind_some_iff.mpr ⟨_,ih.mpr rest,rfl⟩⟩

theorem Ordered.unique {other : Step S E (List A)} (a : Ordered step s xs out)
    (b : Ordered step s xs other) : out = other :=
  Option.some.inj ((visit_iff.mpr a).symm.trans (visit_iff.mpr b))

theorem Ordered.append_failure {ys : List A} {x : X} {e : E} {u : S}
    (before : Ordered step s xs (.ok ys,t)) (failure : step t x = some (.abrupt e,u))
    (after : List X) : Ordered step s (xs ++ x::after) (.abrupt e,u) := by
  induction xs generalizing s ys with
  | nil =>
    have eq := visit_iff.mpr before
    cases eq
    exact .fault failure
  | cons z xs ih =>
    have eq := visit_iff.mpr before
    rw [visit] at eq
    obtain ⟨⟨r,v⟩,first,rest⟩ := Assign.bind_some_iff.mp eq
    cases r with
    | abrupt => cases rest
    | ok a =>
      obtain ⟨⟨r,w⟩,ran,last⟩ := Assign.bind_some_iff.mp rest
      cases r with
      | abrupt => cases last
      | ok => cases last; exact .next first (ih (visit_iff.mp ran))

open Values (Text)

structure Source where
  parameters : Text
  body : Text

def separate (parts : List Text) : Source :=
  match parts.reverse with
  | [] => ⟨[],[]⟩
  | src::args => ⟨List.intercalate [44] args.reverse,src⟩

theorem final_body (args : List Text) (src : Text) :
    separate (args ++ [src]) = ⟨List.intercalate [44] args,src⟩ := by
  rw [separate,List.reverse_append]
  change Source.mk (List.intercalate [44] args.reverse.reverse) src = _
  rw [List.reverse_reverse]

theorem zero_arguments : separate [] = ⟨[],[]⟩ := rfl

def prepare (evalArg : Action S E X A) (convert : Action S E A Text)
    (s : S) (xs : List X) : Option (Step S E Source) := do
  match ← visit evalArg s xs with
  | (.abrupt e,t) => return (.abrupt e,t)
  | (.ok args,t) =>
    match ← visit convert t args with
    | (.abrupt e,u) => return (.abrupt e,u)
    | (.ok parts,u) => return (.ok (separate parts),u)

inductive Prepared (evalArg : Action S E X A) (convert : Action S E A Text)
    (s : S) (xs : List X) : Step S E Source → Prop where
  | argument : Ordered evalArg s xs (.abrupt e,middle) → Prepared evalArg convert s xs (.abrupt e,middle)
  | coercion : Ordered evalArg s xs (.ok args,middle) → Ordered convert middle args (.abrupt e,u) →
      Prepared evalArg convert s xs (.abrupt e,u)
  | normal : Ordered evalArg s xs (.ok args,middle) → Ordered convert middle args (.ok parts,u) →
      Prepared evalArg convert s xs (.ok (separate parts),u)

theorem prepare_iff {evalArg : Action S E X A} {convert : Action S E A Text}
    {result : Step S E Source} :
    prepare evalArg convert s xs = some result ↔ Prepared evalArg convert s xs result := by
  unfold prepare
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,run,next⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | abrupt => cases next; exact .argument (visit_iff.mp run)
    | ok =>
      obtain ⟨⟨r,u⟩,convert,last⟩ := Assign.bind_some_iff.mp next
      cases r with
      | abrupt => cases last; exact .coercion (visit_iff.mp run) (visit_iff.mp convert)
      | ok => cases last; exact .normal (visit_iff.mp run) (visit_iff.mp convert)
  · intro proof
    cases proof with
    | argument ev => rw [visit_iff.mpr ev]; rfl
    | coercion ev co | normal ev co =>
      exact Assign.bind_some_iff.mpr ⟨_,visit_iff.mpr ev,
        Assign.bind_some_iff.mpr ⟨_,visit_iff.mpr co,rfl⟩⟩

end JsProof.Objects.DynamicFunction
