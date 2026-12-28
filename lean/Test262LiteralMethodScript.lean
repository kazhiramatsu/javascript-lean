import Test262LiteralMethodStatic
import Test262LiteralMethodCallRead

/-!
Use the same descriptor operations for literal and shorthand properties. Function and class declarations have explicit global projections. A method whose key is eval is called as a normal receiver reference to fresh user code. It cannot alias the intrinsic eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open GeneratorMeta (unpack repack)

def anonymous (h : Store) : ObjectId × Store :=
  let (p,t) := h.allocate fresh
  let (f,u) := t.allocate (fn GeneratorMeta.functionProto "" 0 [GeneratorMeta.link p true])
  (f,u.setNode p (fresh.put (key "constructor") (.data (.object f) true false true)))

def closure (n : Nat) : Result :=
  let (f,h) := anonymous (save initial "await" (num n))
  ⟨h,some (.object f),[]⟩

def literal (name : String) (n : Nat) : Option Result := do
  let (id,h) := initial.allocate fresh
  pure ⟨← data h id (key name) (num n),some (.object id),[]⟩

def shorthand (name : String) (n : Nat) (expected : Option Nat) : Option Result := do
  let (id,h) := (save initial name (num n)).allocate fresh
  let rhs ← read h name
  let t := save (← data h id (key name) rhs) "object" (.object id)
  match expected with
  | none => pure ⟨t,none,[]⟩
  | some k => pure (result t [.same (← value t id (key name)) (num k)])

def initialThis (strict hasGlobal : Bool) : Store :=
  let h := if hasGlobal then
      save (anonymous initial).2 "global" (AsyncActivation.bindThis globalId strict .absent)
    else initial
  save h "thisValue" (.primitive .null)

def capturedThis (strict gen directive checkGlobal : Bool) : Option Result := do
  let (home,h) := (initialThis strict checkGlobal).allocate fresh
  let (f,t) ← once h home (kind gen) "method" (strict || directive) 0 .capture
  let (_,t) ← call (save t "method" (.object f)) f .absent [] gen
  let expected ← if checkGlobal then read t "global" else some Objects.Value.undef
  pure (result t [.same (← read t "thisValue") expected])

def actual (a b c : ObjectId) : Nat → Option V
  | 0 => some (.object a)
  | 1 => some (.object b)
  | 2 => some (.object c)
  | _ => none

def parameters (strict gen : Bool) (x y z : Nat) : Option Result := do
  let (a,h) := initial.allocate fresh
  let (b,h) := (save h "value1" (.object a)).allocate fresh
  let (c,h) := (save h "value2" (.object b)).allocate fresh
  let h := save (save (save (save h "value3" (.object c)) "arg1" .undef) "arg2" .undef) "arg3" .undef
  let (home,h) := h.allocate fresh
  let (f,t) ← once h home (kind gen) "method" strict 3 .assign
  let t := save t "obj" (.object home)
  let args := [← read t "value1",← read t "value2",← read t "value3"]
  let (_,u) ← call t f (.explicit home) args gen
  pure (result u [.same (← read u "arg1") (← actual a b c x),
    .same (← read u "arg2") (← actual a b c y),.same (← read u "arg3") (← actual a b c z)])

def constructMethod (strict : Bool) : Option Result := do
  let (home,h) := initial.allocate fresh
  let (f,h) ← once h home .ordinary "method" strict 0 .empty
  let (answer,t) ← construct (save h "obj" (.object home)) f
  pure (result t [.throws answer])

def parameter (strict useDefault : Bool) (v x : Text) : Option Result := do
  let input := Objects.Value.primitive (.text v)
  let h := if useDefault then save initial "yield" input else initial
  let (home,h) := h.allocate fresh
  let (f,h) ← once h home .ordinary "method" strict (if useDefault then 0 else 1) (.identity useDefault)
  let args := if useDefault then [] else [input]
  let (r,t) ← call (save h "obj" (.object home)) f (.explicit home) args false
  pure (result t [.same r (.primitive (.text x))])

def special (strict : Bool) (a b x y : Nat) : Option Result := do
  let (home,h) := initial.allocate fresh
  let (_,h) ← once h home .ordinary "eval" strict 0 (.constant (num a))
  let (_,h) ← once h home .ordinary "arguments" strict 0 (.constant (num b))
  let h := save h "o" (.object home)
  let f ← refer h home (ascii "eval") .ordinary
  let (first,t) ← call h f (.explicit home) [] false
  let probe := Probe.same first (num x)
  guard probe.test
  let g ← refer t home (ascii "arguments") .ordinary
  let (second,u) ← call t g (.explicit home) [] false
  pure (result u [probe,.same second (num y)])

def promise (strict : Bool) : Option Result := do
  let (home,h) := initial.allocate fresh
  let (f,h) ← once h home .asyncMethod "method" strict 0 .empty
  let (p,t) ← asyncEmpty (save h "obj" (.object home)) f home
  let t := save t "p" (.object p)
  pure (result t [.truth (← tested t p)])

def evaluate (strict : Bool) : Program → Option Result
  | .staticBlock b => block b
  | .shorthand name n expected => shorthand name n expected
  | .label n => literal "yield" n
  | .closure n => some (closure n)
  | .detached gen directive global => capturedThis strict gen directive global
  | .parameters gen x y z => parameters strict gen x y z
  | .construct => constructMethod strict
  | .yieldParameter useDefault v x => parameter strict useDefault v x
  | .special a b x y => special strict a b x y
  | .promise => promise strict

def run (strict : Bool) (p : Program) : Option Result := do
  guard (p.valid strict)
  let r ← evaluate strict p
  guard (matchesAll r.probes)
  pure r

def Runs (strict : Bool) (p : Program) (r : Result) : Prop :=
  p.valid strict = true ∧ evaluate strict p = some r ∧ ∀ probe ∈ r.probes, Probe.Holds probe

theorem run_iff {mode p r} : run mode p = some r ↔ Runs mode p r := by
  constructor
  · intro ok
    obtain ⟨_,syntaxOk,ok⟩ := unpack ok
    obtain ⟨_,done,ok⟩ := unpack ok
    obtain ⟨_,yes,ok⟩ := unpack ok
    cases ok
    exact ⟨GeneratorMeta.guarded syntaxOk,done,every.mp (GeneratorMeta.guarded yes)⟩
  · rintro ⟨valid,done,checks⟩
    have all := every.mpr checks
    exact repack (show guard (p.valid mode = true) = some () by rw [valid]; rfl)
      (repack done (repack (show guard (matchesAll r.probes = true) = some () by rw [all]; rfl) rfl))

end JsProof.Test262.LiteralMethod
