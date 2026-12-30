import Test262ShadowCallPlain

/-!
Kernel-checked results for the closed call sites. Each statement carries
the observations and the corresponding applications or transfers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCall
open JsProof.Values
open GlobalVisibility (ascii)

inductive Form where
  | decl | expression | asyncFn | generator | asyncGenerator | arrow | proxy
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Callable shape only. None of the targets in the typeof-only program
is entered. A custom apply trap does not affect the IsCallable check. -/
def Form.target (f : Form) : F :=
  let t := inner (.constant .undef)
  match f with
  | .proxy => .proxy 1 t
  | _ => t

def Form.base (f : Form) := match f with
  | .proxy => created
  | _ => initial.fresh

theorem callable (f : Form) :
    ∃ g, Transferred 0 0 f.base (.fn f.target) (.normal (.fn g),f.base.fresh) ∧
      g.realm = 0 ∧ g.id = f.base.next :=
  ⟨_,.wrapped,rfl,rfl⟩

inductive Test where
  | shape (form : Form) (kind : Text)
  | argument (tag : Opaque)
  | result (tag : Opaque)
  | hide (secret : Text) (property invoked : Datum)
  | twice (value : Datum) (left right : Text)
  | proxy (value : Datum) (kind : Text) (plain outside : Datum)
  | exception (yes no expected : Text)
  | sloppy (input expected ending result : Datum)
  deriving Repr, Lean.ToExpr

def distinct (d : Datum) :=
  let t := inner (.constant d)
  Transferred 0 0 initial.fresh (.fn t) (.normal (.fn (exposed (.constant d))),created) ∧
    Transferred 0 0 created (.fn t) (.normal (.fn (.wrapped 0 2 t)),created.fresh) ∧
    (exposed (.constant d)).id ≠ (Fn.wrapped 0 2 t).id

theorem twice_distinct (d : Datum) : distinct d :=
  ⟨.wrapped,.wrapped,(repeated (a:=0) initial.fresh (inner (.constant d)) 0 0).2.2⟩

/-- Strictness of the caller does not leak into the fresh eval code.
The admitted inner scripts have no strict directive. The parameter
environment is mutable, and the var declaration need not use the
name in the final expression. -/
def evalStrict (_caller directive : Bool) := directive

def writeArguments (strict : Bool) (x : Datum) :=
  if strict then none else some (.assigned x : Code)

def publicVar (strict : Bool) (ending : Datum) :=
  if strict then none else some ending

theorem no_leak (strict : Bool) (x ending : Datum) :
    writeArguments (evalStrict strict false) x = some (.assigned x) ∧
    publicVar (evalStrict strict false) ending = some ending ∧
    writeArguments (evalStrict strict true) x = none ∧
    publicVar (evalStrict strict true) ending = none ∧
    Applies run 2 created (exposed (.assigned x)) .undef []
      (.normal (.data x),⟨2,⟨[1],some x⟩⟩) :=
  ⟨rfl,rfl,rfl,rfl,invoke_iff.mp rfl⟩

def Test.Expected : Test → Prop
  | .shape _ s => s = ascii "function"
  | .argument _ | .result _ => True
  | .hide s x d => x = .undef ∧ d = .text s
  | .twice _ a b => a = ascii "function" ∧ b = ascii "function"
  | .proxy d s x y => s = ascii "function" ∧ x = d ∧ y = d
  | .exception a _ x => x = a
  | .sloppy d x j y => x = d ∧ y = j

def Test.executes : Test → Prop
  | .shape f _ =>
    ∃ g, Transferred 0 0 f.base (.fn f.target) (.normal (.fn g),f.base.fresh) ∧
      g.realm = 0 ∧ g.id = f.base.next
  | .argument tag =>
    Applies run 2 created (exposed (.constant .undef)) .undef [.num 1,.opaque tag]
      (.thrown 0 .typeError,created)
  | .result tag =>
    Applies run 2 created (exposed (.ret tag)) .undef [] (.thrown 0 .typeError,⟨2,⟨[1],none⟩⟩)
  | .hide s x d =>
    readSecret (exposed (.secret s)) = x ∧
      Applies run 2 created (exposed (.secret s)) .undef [] (.normal (.data d),⟨2,⟨[1],none⟩⟩)
  | .twice d _ _ => distinct d
  | .proxy d _ x y =>
    let target := Fn.proxy 1 (inner (.constant d))
    let wrapper := Fn.wrapped 0 2 target
    Transferred 0 0 created (.fn target) (.normal (.fn wrapper),created.fresh) ∧
    Applies run 3 created.fresh wrapper .undef [] (.normal (.data x),⟨3,⟨[1],none⟩⟩) ∧
    Applies run 4 ⟨4,⟨[1],none⟩⟩ (.proxy 3 wrapper) .undef []
      (.normal (.data y),⟨4,⟨[1,1],none⟩⟩)
  | .exception a b x =>
    Applies run 4 created.fresh (exposed (.attempt a b)) .undef [.fn (.closure 0 2 .raise)]
      (.normal (.data (.text x)),⟨4,⟨[0,1],none⟩⟩) ∧
    Applies run 2 created (exposed .raise) .undef [] (.thrown 0 .typeError,⟨2,⟨[1],none⟩⟩)
  | .sloppy d x j y =>
    ∀ strict, writeArguments (evalStrict strict false) d = some (.assigned d) ∧
      publicVar (evalStrict strict false) j = some y ∧
      Applies run 2 created (exposed (.assigned d)) .undef []
        (.normal (.data x),⟨2,⟨[1],some d⟩⟩)

theorem Test.realized {test : Test} (ok : test.Expected) : test.executes := by
  cases test with
  | shape => exact callable _
  | argument => exact rejected_argument _ _ 1
  | result => exact rejected_return _ 0
  | twice => exact twice_distinct _
  | hide =>
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨rfl,read_inner _ 0⟩
  | proxy =>
    obtain ⟨_,rfl,rfl⟩ := ok
    exact transparent _ 0
  | exception =>
    cases ok
    exact ⟨local_catch _ _ 0,thrown_return 0⟩
  | sloppy d _ j _ =>
    obtain ⟨h,k⟩ := ok
    cases h;cases k
    intro strict
    have t := no_leak strict d j
    exact ⟨t.1,t.2.1,t.2.2.2.2⟩

end JsProof.Test262.ShadowCall
