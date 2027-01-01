import FlowAsyncSourceTextCreate

/-! Complete allocation first. Then fetch each source slot in declaration
    order and compare its name and actual UTF-16 value to the corresponding
    independent assertion. Either unequal list length is a failure. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSourceTextComposition
open AsyncSourceText (Definition Binding Assertion Policy Address)
open Values (Text)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

def ready (bs : List Binding) := bs.all fun b => b.value.available

def compare (cell : Cell) (a : Assertion) : Code Unit :=
  insist (decide (cell.1 = a.name)) <|
    .read fun s => insist (Text.equal cell.2 a.expected) <|
      .write {s with observations := s.observations ++ [cell]} (.done ())

def observe : List Cell → List Assertion → Code Unit
  | [],[] => .done ()
  | c :: cs,a :: rest => (compare c a).bind fun _ => observe cs rest
  | _,_ => .blocked "unpaired source assertion"

variable {bs more : List Binding} {cs : List Cell} {checks : List Assertion} {s t : World}

theorem allocation : Runs machine (allocate bs) s cs t ↔
    ready bs = true ∧ cs = bs.map actual ∧ t = {s with functions := s.functions ++ cs} := by
  induction bs generalizing s cs with
  | nil =>
    rw [List.map_nil]
    constructor
    · intro h; cases h; exact ⟨rfl,rfl,by rw [List.append_nil]⟩
    · rintro ⟨_,rfl,rfl⟩; rw [List.append_nil]; exact .done
  | cons b bs ih =>
    rw [allocate,Flow.Events.cons,ready,List.all_cons,Bool.and_eq_true,List.map_cons]
    constructor
    · rintro ⟨v,mid,tail,one,rest,rfl⟩
      obtain ⟨ok,rfl,rfl⟩ := declare_iff.mp one
      obtain ⟨all,rfl,rfl⟩ := ih.mp rest
      exact ⟨⟨ok,all⟩,rfl,by dsimp only; rw [List.append_assoc]; rfl⟩
    · rintro ⟨⟨ok,all⟩,rfl,rfl⟩
      refine ⟨_,_,_,declare_iff.mpr ⟨ok,rfl,rfl⟩,ih.mpr ⟨all,rfl,?_⟩,rfl⟩
      dsimp only
      rw [List.append_assoc]
      rfl

theorem append : Runs machine (allocate (bs ++ more)) s cs t ↔
    ∃ head mid tail, Runs machine (allocate bs) s head mid ∧
      Runs machine (allocate more) mid tail t ∧ cs = head ++ tail :=
  Flow.Events.append

theorem guard_iff {ok : Bool} {code : Code Unit} :
    Runs machine (insist ok code) s () t ↔ ok = true ∧ Runs machine code s () t := by
  cases ok with
  | true => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | false =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad.1

theorem compare_iff {c : Cell} {a : Assertion} :
    Runs machine (compare c a) s () t ↔
      c = claim a ∧ t = {s with observations := s.observations ++ [c]} := by
  rw [compare,guard_iff,decide_eq_true_eq,Runs.read_iff,guard_iff,Text.equal_iff,Runs.write_iff]
  constructor
  · rintro ⟨n,v,last⟩
    cases last
    exact ⟨Prod.ext n v,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,.done⟩

theorem observation : Runs machine (observe cs checks) s () t ↔
    cs = checks.map claim ∧ t = {s with observations := s.observations ++ cs} := by
  induction cs generalizing checks s with
  | nil =>
    cases checks with
    | nil =>
      rw [List.append_nil]
      constructor
      · intro h; cases h; exact ⟨rfl,rfl⟩
      · rintro ⟨_,rfl⟩; exact .done
    | cons =>
      constructor
      · intro bad; cases bad
      · intro bad; cases bad.1
  | cons c rest ih =>
    cases checks with
    | nil =>
      constructor
      · intro bad; cases bad
      · intro bad; cases bad.1
    | cons a more =>
      rw [observe,Runs.bind_iff,List.map_cons]
      constructor
      · rintro ⟨⟨⟩,mid,one,tail⟩
        obtain ⟨rfl,rfl⟩ := compare_iff.mp one
        obtain ⟨rfl,rfl⟩ := ih.mp tail
        exact ⟨rfl,by dsimp only; rw [List.append_assoc]; rfl⟩
      · rintro ⟨eq,rfl⟩
        cases eq
        refine ⟨(),_,compare_iff.mpr ⟨rfl,rfl⟩,ih.mpr ⟨rfl,?_⟩⟩
        dsimp only
        rw [List.append_assoc]
        rfl

end JsProof.Test262.AsyncSourceTextComposition
