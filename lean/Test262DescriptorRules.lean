import Test262DescriptorExpressionLaws

/-! Statement rules record intermediate heaps and assertion outcomes.
The throw judgment keeps all effects completed before the abrupt result.
A guarded step additionally excludes an unsupported callback execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

def Bound (h : Store) (x : String) (e : Expr) (t : Store) : Prop :=
  ∃ before v mid, lookup h x = some before ∧
    eval h e = some (.normal v,mid) ∧ t = bindName mid x v

def Verified (h : Store) (obj key expected : Expr) (undo : Bool) (t : Store) : Prop :=
  expectation expected = true ∧
  ∃ target a name b desc c, eval h obj = some (.normal target,a) ∧
    eval a key = some (.normal name,b) ∧ eval b expected = some (.normal desc,c) ∧
    verify c target name desc undo = some t

def Protected (strict requireThrow : Bool) (h : Store) (a : Action) (t : Store) : Prop :=
  perform strict h a = some (.typeError,t) ∨
    (requireThrow = false ∧ ∃ v, perform strict h a = some (.normal v,t))

theorem protectedStep_iff {strict requireThrow : Bool} {h t : Store} {a : Action} :
    protectedStep strict requireThrow h a = some t ↔ Protected strict requireThrow h a t := by
  rw [protectedStep,Protected]
  constructor
  · intro ok
    obtain ⟨⟨result,mid⟩,first,last⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal v =>
      cases requireThrow
      · cases last; exact .inr ⟨rfl,v,first⟩
      · cases last
    | typeError => cases last; exact .inl first
    | throwValue => cases last
  · rintro (failed|⟨rfl,v,normal⟩)
    · rw [failed]; rfl
    · rw [normal]; rfl

def StatementRule (strict helper : Bool) (h : Store) (s : Statement) (t : Store) : Prop :=
  match s with
  | .declare _ none => t = h
  | .declare x (some e) | .assign x e => Bound h x e t
  | .act a => ∃ v, perform strict h a = some (.normal v,t)
  | .caught required a => Protected strict required h a t
  | .deleteTest obj key expected =>
    perform strict h (.delete obj key) = some (.normal (boolean expected),t)
  | .invocation false _ directive a =>
    perform (strict || directive) h a = some (.typeError,t)
  | .invocation true _ directive a =>
    ∃ i, perform (strict || directive) h a = some (.throwValue (.object i),t) ∧
      t.extra.rangeErrors.contains i = true
  | .check e => eval h e = some (.normal (boolean true),t)
  | .same negate left right =>
    ∃ a mid b, eval h left = some (.normal a,mid) ∧ eval mid right = some (.normal b,t) ∧
      (if negate then a ≠ b else a = b)
  | .probe op obj key arg extra => helper = true ∧ runProbe h op obj key arg extra = some t
  | .verify obj key expected undo => helper = true ∧ Verified h obj key expected undo t
  | .enumerate x obj name flag => enumerate h x obj name flag = some t

def Acts (strict helper : Bool) (h : Store) (s : Statement) (t : Store) : Prop :=
  StatementRule strict helper h s t ∧ t.extra.invalid = false

variable {strict helper : Bool} {h t : Store} {x : String} {e : Expr} {s : Statement}

theorem guard_then {α : Type} {b : Bool} {v : α} {f : Option α} :
    (do guard b; f) = some v ↔ b = true ∧ f = some v := by
  cases b
  · exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  · exact ⟨fun ok => ⟨rfl,ok⟩,fun ok => ok.2⟩

theorem bound_iff :
    (do
      let _ ← lookup h x
      let (v,u) ← checkValue h e
      return bindName u x v) = some t ↔ Bound h x e t := by
  constructor
  · intro ok
    obtain ⟨before,old,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨v,u⟩,value,finish⟩ := Assign.bind_some_iff.mp next
    exact ⟨before,v,u,old,checkValue_iff.mp value,(Option.some.inj finish).symm⟩
  · rintro ⟨before,v,u,old,value,rfl⟩
    rw [old,checkValue_iff.mpr value]
    rfl

theorem compare_iff {a b : V} {negate : Bool} :
    (Test262.Properties.same a b != negate) = true ↔ (if negate then a ≠ b else a = b) := by
  cases negate <;> simp [Test262.Properties.same_iff, Bool.eq_false_iff]

theorem same_iff {negate : Bool} {left right : Expr} :
    performStep strict helper h (.same negate left right) = some t ↔
    StatementRule strict helper h (.same negate left right) t := by
  rw [performStep,StatementRule]
  constructor
  · intro ok
    obtain ⟨⟨a,mid⟩,l,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨b,final⟩,r,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨test,eq⟩ := guard_then.mp last
    change some final = some t at eq
    cases eq
    exact ⟨a,mid,b,checkValue_iff.mp l,checkValue_iff.mp r,compare_iff.mp test⟩
  · rintro ⟨a,mid,b,l,r,test⟩
    exact Assign.bind_some_iff.mpr ⟨_,checkValue_iff.mpr l,
      Assign.bind_some_iff.mpr ⟨_,checkValue_iff.mpr r,guard_then.mpr ⟨compare_iff.mpr test,rfl⟩⟩⟩

theorem verify_iff {obj key expected : Expr} {undo : Bool} :
    performStep strict helper h (.verify obj key expected undo) = some t ↔
    StatementRule strict helper h (.verify obj key expected undo) t := by
  rw [performStep,StatementRule,Verified]
  constructor
  · intro ok
    obtain ⟨flags,rest⟩ := guard_then.mp ok
    obtain ⟨⟨target,a⟩,base,r⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨name,b⟩,index,r⟩ := Assign.bind_some_iff.mp r
    obtain ⟨⟨desc,c⟩,attributes,finish⟩ := Assign.bind_some_iff.mp r
    exact ⟨(Bool.and_eq_true_iff.mp flags).1,(Bool.and_eq_true_iff.mp flags).2,
      target,a,name,b,desc,c,checkValue_iff.mp base,checkValue_iff.mp index,
      checkValue_iff.mp attributes,finish⟩
  · rintro ⟨yes,shape,target,a,name,b,desc,c,base,index,attributes,finish⟩
    exact guard_then.mpr ⟨Bool.and_eq_true_iff.mpr ⟨yes,shape⟩,
      Assign.bind_some_iff.mpr ⟨_,checkValue_iff.mpr base,
      Assign.bind_some_iff.mpr ⟨_,checkValue_iff.mpr index,
      Assign.bind_some_iff.mpr ⟨_,checkValue_iff.mpr attributes,finish⟩⟩⟩⟩

end JsProof.Test262.DescriptorScripts
