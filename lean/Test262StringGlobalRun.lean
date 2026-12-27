import Test262StringGlobalEnv

/-! Both var bindings exist before the initializer of toString. The
fresh anonymous function becomes a property of the global object,
which is also the argument to String and the receiver of the hook. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringGlobal
open Objects
open Objects.TopLevel
open StringScripts (World getter)
open Values (Text)

structure Program where
  dest : Key
  body : Text
  category : Text
  expected : Text
  deriving Lean.ToExpr

def Program.tests (p : Program) : List StringCreation.Test :=
  [.typeOf p.category,.compareText true true p.expected]

def receiver (strict : Bool) : StringHint.Evaluate :=
  fun h => some ((Goal.script strict).thisValue 36,h)

def installed (i : ObjectId) (s : Text) : StringSplitOrder.Methods :=
  [(i,.give (.text s))]

def realm (h : World) (i : ObjectId) (s : Text) :=
  StringOverride.realm ⟨h,installed i s⟩

theorem hook {i : ObjectId} (fresh : i ≠ 37) (h : World) (s : Text) (strict : Bool) :
    StringOverride.callable (installed i s) h (.object i) = true ∧
      StringOverride.call (installed i s) h (.object i) ((Goal.script strict).thisValue 36) [] =
        some (.normal (.primitive (.text s)),h) := by
  have lookup : StringSplitOrder.find (installed i s) (.object i) = some (.give (.text s)) := by
    simp only [StringSplitOrder.find,installed,List.find?]
    rw [show (i == i) = true from Nat.beq_refl _]
    rfl
  exact StringOverride.replacement lookup (fun eq => fresh (Objects.Value.object.inj eq)) h _

def execute (p : Program) : Option World := do
  let a ← introduce start name
  let b ← introduce a p.dest
  let (i,_,c) := StringOverride.declare b
  guard (i ≠ 37)
  let d ← place c name (.object i)
  let (.normal (.primitive (.text s)),e) ←
    StringHint.applyString (realm d i p.body) d false (receiver false) | none
  guard (s = p.body)
  let f ← place e p.dest (.primitive (.text s))
  StringCreation.inspect (.primitive (.text s)) f p.tests

def Runs (p : Program) (strict : Bool) (w : World) :=
  ∃ a b i j c d e f, Introduced strict start name a ∧ Introduced strict a p.dest b ∧
    StringOverride.Declared b i j c ∧ Placed strict c name (.object i) d ∧
    StringOverride.callable (installed i p.body) d (.object i) = true ∧
    StringOverride.call (installed i p.body) d (.object i) ((Goal.script strict).thisValue 36) [] =
      some (.normal (.primitive (.text p.body)),d) ∧
    StringHint.Applied (realm d i p.body) d false (receiver strict)
      (.normal (.primitive (.text p.body)),e) ∧
    Placed strict e p.dest (.primitive (.text p.body)) f ∧
    StringCreation.Inspected (.primitive (.text p.body)) f p.tests w

private theorem bound {source : Option World} {next : World → Option World}
    (ok : (source >>= next) = some w) : ∃ h, source = some h ∧ next h = some w :=
  Assign.bind_some_iff.mp ok

private theorem guarded {p : Prop} [Decidable p] {next : Unit → Option World}
    (ok : (guard p >>= next) = some w) : p ∧ next () = some w := by
  by_cases yes : p
  · simp only [guard,yes,ite_true] at ok
    exact ⟨yes,ok⟩
  · simp only [guard,yes,ite_false] at ok
    cases ok

theorem ran (ok : execute p = some w) (strict : Bool) : Runs p strict w := by
  unfold execute at ok
  obtain ⟨a,first,more⟩ := bound (source := introduce start name) ok
  obtain ⟨b,second,rest⟩ := bound (source := introduce a p.dest) more
  obtain ⟨i,j,c,allocation⟩ : ∃ i j c, StringOverride.declare b = (i,j,c) := by
    let triplet := StringOverride.declare b
    exact ⟨triplet.1,triplet.2.1,triplet.2.2,rfl⟩
  rw [allocation] at rest
  obtain ⟨fresh,rest⟩ := guarded rest
  obtain ⟨d,fn,run⟩ := bound (source := place c name (.object i)) rest
  obtain ⟨⟨v,e⟩,call,after⟩ := Assign.bind_some_iff.mp run
  cases v with
  | typeError | throwValue => cases after
  | normal arg =>
    cases arg with
    | object | symbol => cases after
    | primitive datum =>
      cases datum <;> try cases after
      rename_i s
      obtain ⟨same,after⟩ := guarded after
      subst s
      obtain ⟨f,out,seen⟩ := bound (source := place e p.dest (.primitive (.text p.body))) after
      have active := hook fresh d p.body strict
      exact ⟨a,b,i,j,c,d,e,f,introduced first strict,introduced second strict,
        StringOverride.declared allocation,placed fn strict,active.1,active.2,
        StringHint.applied call,placed out strict,StringCreation.inspect_iff.mp seen⟩

def Verified (p : Program) := ∃ w, ∀ strict, Runs p strict w
def check (p : Program) := (execute p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok; cases ok
  | some w => exact ⟨w,ran hit⟩

end JsProof.Test262.StringGlobal
