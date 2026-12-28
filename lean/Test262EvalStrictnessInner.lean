import Test262EvalStrictnessState
import Test262CompoundNumbers
import Test262Reflexivity

/-!
Only ASCII whitespace may precede the raw directive. The tokenized literal must agree. An escaped lookalike cannot enable strict mode. Our non-strict counter forms run after the with environment has been removed. A rejected strict counter form is unsupported rather than a fabricated exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalStrictness
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open AnnexEval (State)
open EvalResult (Site Engine)

inductive Before where
  | reserved | objectEnv | missing
  deriving Lean.ToExpr,DecidableEq

inductive Body where
  | declare (position : Place)
  | assign
  | count (first : Before)
  deriving Lean.ToExpr,DecidableEq

structure UnitBody where
  directive : Bool
  code : Body
  deriving Lean.ToExpr,DecidableEq

def trim : Text → Text
  | 32 :: cs | 9 :: cs | 10 :: cs | 13 :: cs | 11 :: cs | 12 :: cs => trim cs
  | cs => cs

def directive (text : Text) := LexicalDynamic.exactDirective (trim text)

theorem exact_text {text} :
    directive text = true ↔ (trim text).take 13 = ascii "'use strict';" ∨
      (trim text).take 13 = ascii "\"use strict\";" :=
  LexicalDynamic.directive_iff

def body : Tokens → Option Body
  | ⟨.lc,_⟩ :: ts => do
    let [] ← take [.word "function",.word "f",.lp,.rp,.lc,.rc,.rc] ts | none
    pure (.declare .block)
  | ⟨.word "switch",_⟩ :: ts => do
    let ts ← take [.lp,.number 1,.rp,.lc] ts
    let (pos,ts) ← match ts with
      | ⟨.word "default",_⟩ :: more => pure (Place.fallback,more)
      | other => do pure (Place.selected,← take [.word "case",.number 1] other)
    let [] ← take [.colon,.word "function",.word "f",.lp,.rp,.lc,.rc,.rc] ts | none
    pure (.declare pos)
  | ts => do
    let (first,ts) ← match ts with
      | ⟨.word "var",_⟩ :: t => do pure (Before.reserved,← take [.word "static",.semi] t)
      | ⟨.word "with",_⟩ :: t => do pure (Before.objectEnv,← take [.lp,.lc,.rc,.rp,.lc,.rc] t)
      | t => do pure (Before.missing,← take [.word "unresolvable",.eq,.word "null",.semi] t)
    if ts.isEmpty && decide (first = .missing) then pure .assign
    else
      let [] ← take [.word "count",.addEq,.number 1,.semi] ts | none
      pure (.count first)

def readBody (text : Text) : Option UnitBody := do
  let ts ← AnnexConflict.rescan text
  let tail ← LexicalDynamic.skipDirective (directive text) ts
  let code ← body tail
  pure ⟨directive text,code⟩

def Recovered (text : Text) (unit : UnitBody) :=
  ∃ ts tail, AnnexConflict.Recovered text ts ∧ unit.directive = directive text ∧
    LexicalDynamic.skipDirective unit.directive ts = some tail ∧ body tail = some unit.code

theorem recovered {text unit} (ok : readBody text = some unit) : Recovered text unit := by
  obtain ⟨ts,scanned,ok⟩ := unpack ok
  obtain ⟨tail,skipped,ok⟩ := unpack ok
  obtain ⟨code,parsed,ok⟩ := unpack ok
  cases ok
  exact ⟨ts,tail,AnnexConflict.rescan_sound scanned,rfl,skipped,parsed⟩

def stepBefore (s : State) : Before → Option State
  | .reserved => do
    let g ← LexicalDynamic.declare s.globals (key "static") true
    pure {s with globals := g}
  | .objectEnv =>
    let (_,h) := s.functions.fresh .plain {prototype := some 0}
    some {s with functions := h}
  | .missing => do
    let (.normal _,t) ← unresolvable s false | none
    pure t

def next (x : Values.Number) : Option Values.Number :=
  if x = .ofNat 0 then some (.ofNat 1)
  else if x = .ofNat 1 then some (.ofNat 2)
  else if x = .ofNat 2 then some (.ofNat 3)
  else none

theorem next_exact {old new} (h : next old = some new) :
    Compound.ArithmeticNumber.sum old (.ofNat 1) = some new := by
  unfold next at h
  split at h
  · rename_i n
    subst old
    cases h
    kernel_rfl
  split at h
  · rename_i n
    subst old
    cases h
    kernel_rfl
  split at h
  · rename_i n
    subst old
    cases h
    kernel_rfl
  · cases h

def addOne (s : State) : Option (EvalResult.Completion × State) := do
  let .primitive (.number old) ← AnnexEval.own s.globals "count" | none
  let next ← next old
  let v := Objects.Value.primitive (.number next)
  let g ← AnnexEval.overwrite s.globals "count" v
  pure (.normal v,{s with globals := g})

def evaluate (_direct strict : Bool) (unit : UnitBody) (s : State) :
    Option (EvalResult.Completion × State) :=
  match unit.code with
  | .declare form => if strict then strictBlock s unit.directive form else none
  | .assign => unresolvable s strict
  | .count first => do
    guard (!strict)
    addOne (← stepBefore s first)

def decode (text : Text) : Option (EvalResult.Decoded UnitBody) := do
  let unit ← readBody text
  pure (.body unit.directive unit)

def engine : Engine UnitBody State := ⟨decode,evaluate⟩

def invoke (site : Site) (text : Text) (s : State) :=
  EvalResult.perform engine true site (.primitive (.text text)) s

theorem invoke_iff {site text s c t} :
    invoke site text s = some (c,t) ↔
      ∃ unit result, readBody text = some unit ∧ Recovered text unit ∧
        evaluate site.direct (site.strict unit.directive) unit s = some (result,t) ∧
        c = EvalResult.transfer result := by
  constructor
  · intro ok
    unfold invoke EvalResult.perform at ok
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨parsed,shape,ok⟩ := unpack ok
    obtain ⟨u,read,shape⟩ := unpack shape
    cases shape
    obtain ⟨⟨r,z⟩,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨u,r,read,recovered read,ran,rfl⟩
  · rintro ⟨unit,result,read,_,ran,rfl⟩
    exact EvalResult.completed (e := engine) (site := site) (repack read rfl) ran

theorem strict_only {direct strict flag pos s c t}
    (ok : evaluate direct strict ⟨flag,.declare pos⟩ s = some (c,t)) :
    strict = true ∧ t.globals = s.globals ∧ t.locals = s.locals ∧
    AnnexEval.invoke t (privateFrame s).localF = some .undef := by
  cases strict with
  | false => cases ok
  | true =>
    change strictBlock s flag pos = some (c,t) at ok
    rw [(selected s flag pos).1] at ok
    cases ok
    exact ⟨rfl,rfl,rfl,(selected s flag pos).2.1⟩

end JsProof.Test262.EvalStrictness
