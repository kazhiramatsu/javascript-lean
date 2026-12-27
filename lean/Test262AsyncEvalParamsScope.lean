import Test262AsyncEvalParamsSyntax

/-!
FunctionDeclarationInstantiation for sloppy, non-arrow entries with a parameter expression. All names are reserved before any default runs. The preceding argument receives undefined. A following argument remains uninitialized. Without an explicit arguments parameter, an unmapped arguments object is installed even if the body later declares that name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
inductive Slot where
  | uninitialized
  | undefined
  | unmappedArguments
  deriving Repr, DecidableEq

abbrev Frame := List (String × Slot)

def Position.names : Position → List String
  | .before => ["arguments","p"]
  | .after => ["p","arguments"]
  | .absent => ["p"]

def Position.origin : Position → Slot
  | .before => .undefined
  | .after => .uninitialized
  | .absent => .unmappedArguments

def makeArguments (expr : Bool) (names : List String) (body : Body) : Bool :=
  !Defaults.Read.present "arguments" names &&
    (expr || (body != .function && body != .lexical))

def reserve (names : List String) : Frame := names.map (fun x => (x,.uninitialized))

def install (names : List String) (body : Body) : Frame :=
  let slots := reserve names
  if makeArguments true names body then ("arguments",.unmappedArguments) :: slots else slots

def assignSlot (name : String) : Frame → Frame
  | [] => []
  | (key,v) :: more => if key = name then (key,.undefined) :: more
    else (key,v) :: assignSlot name more

def lookup (name : String) : Frame → Option Slot
  | [] => none
  | (key,v) :: more => if key = name then some v else lookup name more

def Function.frame (f : Function) : Frame :=
  let slots := install f.position.names f.body
  if f.position == .before then assignSlot "arguments" slots else slots

def Function.interval (f : Function) : ScopeEval.Interval :=
  [[],f.frame.map Prod.fst]

theorem origin (f : Function) : lookup "arguments" f.frame = some f.position.origin ∧
    lookup "p" f.frame = some .uninitialized := by
  rcases f with ⟨_,_,pos,_,_⟩
  cases pos <;> exact ⟨rfl,rfl⟩

theorem body_later (f : Function) (body : Body) :
    {f with body}.frame = f.frame := by
  rcases f with ⟨_,_,pos,_,_⟩
  cases pos <;> rfl

theorem initialized_names (x : String) (slots : Frame) :
    (assignSlot x slots).map Prod.fst = slots.map Prod.fst := by
  induction slots with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨key,v⟩ := pair
    rw [assignSlot]
    by_cases h : key = x
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h,List.map_cons,List.map_cons,ih]

theorem reserved_names (xs : List String) : (reserve xs).map Prod.fst = xs := by
  unfold reserve
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,ih]

theorem installed (names : List String) (body : Body) :
    "arguments" ∈ (install names body).map Prod.fst := by
  unfold install makeArguments
  cases h : Defaults.Read.present "arguments" names with
  | true =>
    change "arguments" ∈ (reserve names).map Prod.fst
    rw [reserved_names]
    exact Defaults.Read.present_iff.mp h
  | false => exact .head _

theorem present (f : Function) : "arguments" ∈ f.frame.map Prod.fst := by
  unfold Function.frame
  dsimp only
  cases (f.position == Position.before) with
  | false => exact installed f.position.names f.body
  | true =>
    change "arguments" ∈ (assignSlot "arguments" (install f.position.names f.body)).map Prod.fst
    rw [initialized_names]
    exact installed f.position.names f.body

end JsProof.Test262.AsyncEvalParams
