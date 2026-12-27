import Test262DescriptorHelpers

/-! Whole-program execution starts from declaration instantiation. The
requested sloppy and strict executions start independently. The callback
of assert.throws must itself produce the expected exception. Unsupported
evaluation has no result and cannot pass that assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

def catches (requireThrow : Bool) : Objects.Completion V → Bool
  | .normal _ => !requireThrow
  | .typeError => true
  | .throwValue _ => false

def protectedStep (strict requireThrow : Bool) (h : Store) (a : Action) : Option Store := do
  let (result,t) ← perform strict h a
  guard (catches requireThrow result)
  return t

def performStep (strict helper : Bool) (h : Store) : Statement → Option Store
  | .declare _ none => some h
  | .declare x (some e) | .assign x e => do
    let _ ← lookup h x
    let (v,t) ← checkValue h e
    return bindName t x v
  | .act a => do
    let (.normal _,t) ← perform strict h a | none
    return t
  | .caught requireThrow a => protectedStep strict requireThrow h a
  | .deleteTest obj key expected => do
    let (.normal (.primitive (.flag v)),t) ← perform strict h (.delete obj key) | none
    guard (v == expected)
    return t
  | .invocation true _ directive a => do
    let (.throwValue (.object i),t) ← perform (strict || directive) h a | none
    guard (t.extra.rangeErrors.contains i)
    return t
  | .invocation false _ directive a => do
    let (.typeError,t) ← perform (strict || directive) h a | none
    return t
  | .check e => do
    let (.primitive (.flag true),t) ← checkValue h e | none
    return t
  | .same negate left right => do
    let (a,t) ← checkValue h left
    let (b,u) ← checkValue t right
    guard (Test262.Properties.same a b != negate)
    return u
  | .probe op obj key arg extra => if helper then runProbe h op obj key arg extra else none
  | .verify obj key expected undo => do
    guard (helper && expectation expected)
    let (target,t) ← checkValue h obj
    let (name,u) ← checkValue t key
    let (desc,v) ← checkValue u expected
    verify v target name desc undo
  | .enumerate x obj name flag => enumerate h x obj name flag

def step (strict helper : Bool) (h : Store) (s : Statement) : Option Store := do
  let t ← performStep strict helper h s
  guard (!t.extra.invalid)
  return t

def run (strict helper : Bool) (h : Store) : List Statement → Option Store
  | [] => some h
  | s :: ss => do
    let t ← step strict helper h s
    run strict helper t ss

def observes : Statement → Bool
  | .check _ | .same .. | .invocation .. | .deleteTest .. | .caught true _ | .verify .. | .probe .. => true
  | _ => false

/-- Certain positive Test262 cases consist solely of one mutating
Object method call. For such a case the asserted behavior is normal
completion. A missing rule, a throw or an empty script cannot pass. -/
def obligation (p : List Statement) : Bool :=
  match p with
  | [.act (.evaluate (.apply .prevent ..))]
  | [.act (.evaluate (.apply (.integrity (.set _)) ..))] => true
  | _ => p.any observes

def accepts (strict helper : Bool) (p : List Statement) : Bool :=
  (run strict helper (initial p) p).isSome

def check (m : Modes) (helper : Bool) (p : List Statement) : Bool :=
  obligation p && (!m.includes false || accepts false helper p) &&
    (!m.includes true || accepts true helper p)

end JsProof.Test262.DescriptorScripts
