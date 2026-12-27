import Test262StringReplacerProperty

/-! A boxed String and a different replacement, or a shared object
with an observable throwing toString method. Pattern.toString is an
independent throwing function in both variants. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringReplacer
open Objects
open StringPoison (Frame)
open Values (Text)

inductive Mode where
  | separate (text : Text)
  | shared (reason : Text)
  deriving Repr, Lean.ToExpr

structure Setup where
  rx : StringFlags.Literal
  reason : Text
  mode : Mode
  deriving Repr, Lean.ToExpr

structure Inputs where
  receiver : ObjectId
  replacement : ObjectId
  frame : Frame

def poison (reason : Text) := StringPoison.Literal.ordinary
  [(Conversion.toStringKey,.blocked true reason)]

def arguments (s : Frame) : Mode → Option Inputs
  | .separate text => do
    guard (StringEdition.supported (.text text))
    let box ← Boxing.run StringEdition.boxing s.heap .construct (.primitive (.text text))
    let .normal recv := box.result | none
    let (other,t) ← StringPoison.load (s.put box.heap) (.ordinary [])
    if recv ≠ other then return ⟨recv,other,t⟩ else none
  | .shared reason => do
    let (i,t) ← StringPoison.load s (poison reason)
    return ⟨i,i,{t with poison := some i}⟩

inductive Bound (s : Frame) : Mode → Inputs → Prop where
  | separate {box : Boxing.Trace StringScripts.State} :
      StringEdition.supported (.text text) = true →
      Boxing.Executes StringEdition.boxing s.heap .construct (.primitive (.text text)) box →
      box.result = .normal recv →
      StringPoison.Loaded (s.put box.heap) (.ordinary []) other t →
      recv ≠ other → Bound s (.separate text) ⟨recv,other,t⟩
  | shared : StringPoison.Loaded s (poison reason) i t →
      Bound s (.shared reason) ⟨i,i,{t with poison := some i}⟩

theorem bound (ok : arguments s mode = some args) : Bound s mode args := by
  cases mode with
  | separate text =>
    rw [arguments,guard] at ok
    split at ok
    next valid =>
      obtain ⟨_,_,ok'⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨box,wrapped,tail⟩ := Assign.bind_some_iff.mp ok'
      split at tail
      next recv norm =>
        obtain ⟨⟨other,t⟩,plain,finish⟩ := Assign.bind_some_iff.mp tail
        dsimp only at finish
        split at finish
        next ne =>
          cases finish
          exact .separate valid (Boxing.run_iff.mp wrapped) norm (StringPoison.loaded plain) ne
        next => cases finish
      next => cases tail
    next => cases ok
  | shared reason =>
    obtain ⟨⟨i,t⟩,loaded,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .shared (StringPoison.loaded loaded)

structure Context where
  pattern : ObjectId
  function : ObjectId
  args : Inputs

def arm (s : Frame) (fn : ObjectId) (reason : Text) :=
  {s with handlers := (fn,⟨false,reason⟩) :: s.handlers}

def prepare (setup : Setup) : Option Context := do
  let (i,r) ← StringPoison.load {} (.regexp setup.rx)
  let (f,s) ← install r i StringFlags.replacementKey
  let (g,t) ← install s i Conversion.toStringKey
  let args ← arguments (arm t g setup.reason) setup.mode
  return ⟨i,f,args⟩

def Prepared (setup : Setup) (x : Context) :=
  ∃ r s g t, StringPoison.Loaded {} (.regexp setup.rx) x.pattern r ∧
    Installed r x.pattern StringFlags.replacementKey x.function s ∧
    Installed s x.pattern Conversion.toStringKey g t ∧
    Bound (arm t g setup.reason) setup.mode x.args

theorem prepared (ok : prepare setup = some x) : Prepared setup x := by
  obtain ⟨⟨i,r⟩,start,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨f,s⟩,first,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨g,t⟩,second,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨args,got,finish⟩ := Assign.bind_some_iff.mp tail
  cases finish
  exact ⟨r,s,g,t,StringPoison.loaded start,installed first,installed second,bound got⟩

end JsProof.Test262.StringReplacer
