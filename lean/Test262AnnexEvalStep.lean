import Test262AnnexEvalBindings

/-!
An assignment expression returns the captured value. A var or ordinary function declaration returns empty. If and switch apply UpdateEmpty, giving undefined for the selected declaration. Calls are restricted to functions allocated by this evaluator, and typeof is accepted only when callability is established.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open GeneratorMeta (unpack repack num str)

def read (home : Home) (s : State) : Source → Option V
  | .f => get s home .f
  | .snapshot name => own s.globals name.spelling

def evaluate (s : State) (v : V) : Test → Option V
  | .identity => some v
  | .call => invoke s v
  | .functionType => do
    let .object i := v | none
    guard (s.functions.role i).callable
    pure (str "function")

def compare (home : Home) (q : Probe) (s : State) : Option State := do
  let v ← read home s q.source
  let a ← evaluate s v q.test
  guard (Properties.same a q.expected.value)
  pure {s with checked := s.checked+1}

def Compared (home : Home) (q : Probe) (s : State) :=
  ∃ v, read home s q.source = some v ∧ evaluate s v q.test = some q.expected.value

theorem compare_iff {home q s t} :
    compare home q s = some t ↔ Compared home q s ∧ t = {s with checked := s.checked+1} := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨x,b,ok⟩ := unpack ok
    obtain ⟨⟨⟩,g,eq⟩ := unpack ok
    have v := (Properties.same_iff ..).mp (ScopeEval.allowed g)
    subst x
    cases eq
    exact ⟨⟨_,a,b⟩,rfl⟩
  · rintro ⟨⟨_,a,b⟩,rfl⟩
    refine repack a (repack b (repack (x := ()) ?_ rfl))
    unfold guard
    rw [ite_eq_left ((Properties.same_iff ..).mpr rfl)]
    rfl

abbrev Outcome := Option V × State

def save (home : Home) (dest : Slot) (s : State) : Option Outcome := do
  let v ← get s home .f
  let g ← overwrite s.globals dest.spelling v
  pure (some v,{s with globals := g})

theorem saved {home dest s result t} (ok : save home dest s = some (result,t)) :
    ∃ v, get s home .f = some v ∧ result = some v ∧
      read .global t (.snapshot dest) = some v ∧ t.functions = s.functions ∧
      t.returns = s.returns := by
  obtain ⟨_,got,ok⟩ := unpack ok
  obtain ⟨_,marked,eq⟩ := unpack ok
  cases eq
  obtain ⟨_,_,_,_,rfl⟩ := overwrite_iff.mp marked
  exact ⟨_,got,rfl,repack (Objects.Object.own_put ..) rfl,rfl,rfl⟩

def blockValue : Form → Option V
  | .block => none
  | _ => some .undef

def step (home : Home) (s : State) : Command → Option Outcome
  | .block b => do pure (blockValue b.form,← executeBlock home b s)
  | .declare _ => some (none,s)
  | .variableF n => do pure (none,← write home .f (num n) s)
  | .save x => save home x s
  | .assertion q => do pure (some .undef,← compare home q s)

inductive Step (home : Home) (s : State) : Command → Outcome → Prop where
  | block : b.form.selected = some .f → Installed home b.result s t →
      Step home s (.block b) (blockValue b.form,t)
  | declaration : Step home s (.declare result) (none,s)
  | assign : write home .f (num n) s = some t → Step home s (.variableF n) (none,t)
  | capture : save home x s = some out → Step home s (.save x) out
  | check : Compared home q s →
      Step home s (.assertion q) (some .undef,{s with checked := s.checked+1})

theorem step_iff {home s c out} : step home s c = some out ↔ Step home s c out := by
  constructor
  · intro ok
    cases c with
    | block b =>
      obtain ⟨_,done,eq⟩ := unpack (show step home s (.block b) = some out from ok)
      cases eq
      exact .block (selects _) (executeBlock_iff.mp done).2
    | declare result => cases ok;exact .declaration
    | variableF n =>
      rw [step] at ok
      obtain ⟨_,done,eq⟩ := unpack ok
      cases eq
      exact .assign done
    | save x => exact .capture ok
    | assertion q =>
      rw [step] at ok
      obtain ⟨_,done,eq⟩ := unpack ok
      obtain ⟨a,rfl⟩ := compare_iff.mp done
      cases eq
      exact .check a
  · intro ok
    cases ok with
    | block chosen installed => exact repack (executeBlock_iff.mpr ⟨chosen,installed⟩) rfl
    | declaration => rfl
    | assign done => exact repack done rfl
    | capture done => exact done
    | check a => exact repack (compare_iff.mpr ⟨a,rfl⟩) rfl

end JsProof.Test262.AnnexEval
