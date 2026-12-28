import Test262AnnexResolutionScope

/-!
Read every argument of the direct eval series. Reserved word positions, the restricted productions following throw and async, all array holes and loop initializer positions are checked. A missing or reordered evaluation cannot produce the designated sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexResolution
open AnnexEval (V State Form)
open GeneratorMeta (key str repack unpack)
open Values (Text)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AnnexEval (Reader actual)
open AnnexConflict (Decoded textArgument text_sound)
open AsyncFromSync (start take)

def declaration : Reader Declaration := fun ts => do
  match ts with
  | ⟨.word "var",_⟩::t =>
    pure (.variableName .statement,← take [.word "err",.semi] t)
  | ⟨.word "for",_⟩::t =>
    let t ← take [.lp,.word "var",.word "err"] t
    let (h,t) ← match t with
      | ⟨.semi,_⟩::t => do pure (Header.classic,← take [.word "false",.semi] t)
      | ⟨.word "in",_⟩::t => do pure (.enumerate,← take [.lb,.rb] t)
      | ⟨.word "of",_⟩::t => do pure (.iterate,← take [.lb,.rb] t)
      | _ => none
    pure (.variableName h,← take [.rp,.lc,.rc] t)
  | _ =>
    let (asyncFlag,t) ← match ts with
      | ⟨.word "async",_⟩::_ => do pure (true,← start "async" ts)
      | _ => pure (false,ts)
    let t ← take [.word "function"] t
    let (kind,t) := match t with
      | ⟨.star,_⟩::rest => (if asyncFlag then Kind.stream else Kind.generator,rest)
      | _ => (if asyncFlag then Kind.asynchronous else Kind.ordinary,t)
    pure (.hoist kind,← take [.word "err",.lp,.rp,.lc,.rc] t)

def many : Nat → Reader (List (List Text))
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    let (chunks,t) ← actual ts
    let (xs,t) ← many n t
    pure (chunks::xs,t)

def decode : List (List Text) → Option (List Declaration)
  | [] => some []
  | x::xs => do
    let d ← textArgument declaration x
    pure (d::(← decode xs))

inductive Bodies : List (List Text) → List Declaration → Prop
  | nil : Bodies [] []
  | cons : Decoded declaration chunks d → Bodies xs ds → Bodies (chunks::xs) (d::ds)

theorem decoded {xs ds} (ok : decode xs = some ds) : Bodies xs ds := by
  induction xs generalizing ds with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [decode] at ok
    obtain ⟨_,got,ok⟩ := unpack ok
    obtain ⟨_,more,ok⟩ := unpack ok
    cases ok
    exact .cons (text_sound got) (ih more)

theorem Bodies.length {xs ds} (ok : Bodies xs ds) : xs.length = ds.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

inductive Input where
  | readback (chunks : List Text) (expected : AnnexEval.Literal)
  | caught (args : List (List Text))
  deriving Lean.ToExpr

def source (ts : Tokens) : Option Input := do
  match ts with
  | ⟨.word "var",_⟩::t =>
    let (arg,t) ← actual (← take [.word "err",.semi] t)
    let t ← take [.word "try",.lc,.word "f",.semi,.rc,.word "catch",.lp,.word "exception",
      .rp,.lc,.word "err",.eq,.word "exception",.semi,.rc] t
    let (n,[]) ← AnnexBinding.claim [.word "err"] t | none
    pure (.readback arg n)
  | _ =>
    let t ← take [.word "try",.lc] ts
    let t ← take [.word "null",.semi,.rc,.word "catch",.lp,.word "err",.rp,.lc] (← start "throw" t)
    let (args,t) ← many calls.length t
    let [] ← take [.rc] t | none
    pure (.caught args)

inductive Program where
  | readback (form : Form) (expected : AnnexEval.Literal)
  | caught (ds : List Declaration)
  deriving Lean.ToExpr

def compile : Input → Option Program
  | .readback chunks n => do pure (.readback (← textArgument AnnexBinding.voidBranch chunks) n)
  | .caught args => do pure (.caught (← decode args))

def parse (ts : Tokens) := source ts >>= compile

inductive Linked (ts : Tokens) : Program → Prop
  | readback : source ts = some (.readback chunks n) →
      Decoded AnnexBinding.voidBranch chunks form → Linked ts (.readback form n)
  | caught : source ts = some (.caught args) → Bodies args ds → Linked ts (.caught ds)

theorem linked {ts p} (ok : parse ts = some p) : Linked ts p := by
  obtain ⟨r,src,ok⟩ := unpack ok
  cases r with
  | readback chunks n =>
    obtain ⟨_,found,eq⟩ := unpack ok
    cases eq
    exact .readback src (text_sound found)
  | caught args =>
    obtain ⟨_,found,eq⟩ := unpack ok
    cases eq
    exact .caught src (decoded found)

end JsProof.Test262.AnnexResolution
