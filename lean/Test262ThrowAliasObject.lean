import Test262ThrowAliasReference

/-!
An ordinary object with fixed data and method slots. Read operations use the same object for receiver and base. The field named eval points at the fourth object ID, a user function returning a literal. No direct or indirect string compilation occurs here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowAlias
open JsProof.Objects (ObjectId Key Heap Calls Object Descriptor)
open JsProof.Values (Text)
open GeneratorMeta (ascii unpack repack)

structure Methods where
  valueOf : Text
  parseInt : Text
  evaluate : Text
  parseFloat : Text
  isNaN : Text
  isFinite : Text
  deriving Lean.ToExpr

structure Literal where
  p1 : Text
  p2 : Text
  p3 : Text
  value : Text
  nan : Text
  infinity : Text
  methods : Methods
  i : Nat
  deriving Lean.ToExpr

def field (s : String) : Key := .string (ascii s)
def str (x : Text) := Objects.Value.primitive (.text x)
def num (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def data (s : String) (v : Objects.Value) := (field s,Descriptor.fresh v)

def Literal.object (o : Literal) : Object := { prototype := some 0, properties := [
  data "p1" (str o.p1),data "p2" (str o.p2),data "p3" (str o.p3),
  data "value" (str o.value),data "valueOf" (.object 2),data "parseInt" (.object 3),
  data "NaN" (str o.nan),data "Infinity" (str o.infinity),data "eval" (.object 4),
  data "parseFloat" (.object 5),data "isNaN" (.object 6),data "isFinite" (.object 7),
  data "i" (num o.i)] }

abbrev World := Heap Methods
def Literal.world (o : Literal) : World := ⟨[{},o.object,{},{},{},{},{},{}],o.methods⟩

def method (m : Methods) : ObjectId → Option Text
  | 2 => some m.valueOf
  | 3 => some m.parseInt
  | 4 => some m.evaluate
  | 5 => some m.parseFloat
  | 6 => some m.isNaN
  | 7 => some m.isFinite
  | _ => none

def invoke : Calls Methods
  | id,.object 1,[],s =>
    match method s.extra id with
    | some msg => (.normal (str msg),s)
    | none => (.typeError,s)
  | _,_,_,s => (.typeError,s)

theorem own_eval (lit : Literal) :
    Objects.Get invoke lit.world 1 (field "eval") (.object 1) 1
      (.normal (.object 4),lit.world) ∧
    invoke 4 (.object 1) [] lit.world = (.normal (str lit.methods.evaluate),lit.world) :=
  ⟨TryFlow.data_read (o := lit.object) (w := true) (e := true) (c := true) rfl rfl _,rfl⟩

theorem own_i (lit : Literal) :
    lit.object.own (field "i") = some (.fresh (num lit.i)) := rfl

structure Expectations where
  first : Text
  value : Text
  call : Text
  deriving Lean.ToExpr

def read (s : World) (i : ObjectId) (name : String) : Option Objects.Value := do
  let (.normal x,_) ← Objects.get invoke s i (field name) (.object i) 1 | none
  pure x

def inspect (wants : Expectations) : TryFlow.Handler World Objects.Value
  | .object i,s => do
    let x ← read s i "p1"
    guard (x = str wants.first)
    let y ← read s i "value"
    guard (y = str wants.value)
    let .object f ← read s i "eval" | none
    let (.normal z,w) := invoke f (.object i) [] s | none
    guard (z = str wants.call)
    pure (.normal none,w)
  | _,_ => none

def Expectations.Hold (claims : Expectations) (lit : Literal) :=
  lit.p1 = claims.first ∧ lit.value = claims.value ∧ lit.methods.evaluate = claims.call

theorem str_injective {x y} (h : str x = str y) : x = y := by
  cases h
  rfl

theorem inspect_iff {claims : Expectations} {lit : Literal} {out} :
    TryFlow.catcher 1 (inspect claims) lit.world = some out ↔
    claims.Hold lit ∧ out = (.normal (some .undef),lit.world) := by
  rw [TryFlow.catcher_iff]
  have compute : inspect claims (.object 1) lit.world = (do
      guard (str lit.p1 = str claims.first)
      guard (str lit.value = str claims.value)
      guard (str lit.methods.evaluate = str claims.call)
      pure (.normal none,lit.world)) := rfl
  constructor
  · rintro ⟨r,h,e⟩
    rw [compute] at h
    obtain ⟨_,hx,h⟩ := unpack h
    obtain ⟨_,hy,h⟩ := unpack h
    obtain ⟨_,hz,h⟩ := unpack h
    cases h
    unfold guard at hx hy hz
    split at hx
    · split at hy
      · split at hz
        · exact ⟨⟨str_injective (by assumption),str_injective (by assumption),
                   str_injective (by assumption)⟩,e.symm⟩
        · cases hz
      · cases hy
    · cases hx
  · rintro ⟨⟨hx,hy,hz⟩,rfl⟩
    refine ⟨(.normal none,lit.world),?_,rfl⟩
    rw [compute]
    refine repack (x := ()) ?_ (repack (x := ()) ?_ (repack (x := ()) ?_ rfl))
    · unfold guard;rw [hx,ite_eq_left rfl];rfl
    · unfold guard;rw [hy,ite_eq_left rfl];rfl
    · unfold guard;rw [hz,ite_eq_left rfl];rfl

end JsProof.Test262.ThrowAlias
