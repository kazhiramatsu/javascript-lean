import Test262EvalScopesThis

/-!
Global lexical records are distinct from the global object's data properties. Entering a block shadows x in the local chain alone. The strict directive in the second inner text changes no lookup path. Both outer writes are retained and checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalScopes
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open FunctionAccess (Mode)
open Objects.Compound
open EvalResult (Site Engine)
open GeneratorMeta (hidden flag)

structure Heritage where
  outside : Text
  inside : Text
  nonStrict : Call
  strict : Call
  first : Text
  firstMessage : Text
  last : Text
  lastMessage : Text
  deriving Lean.ToExpr

def Heritage.environment (p : Heritage) :=
  let s := initial [variableSlot "actualStrict" .undef,variableSlot "actualNonStrict" .undef] []
  let chain : Chain := [.frame 0,global]
  let base := {s with chain,outer := chain}
  ((base.bind 0 "x" (literal p.outside)).frame 4).bind 4 "x" (literal p.inside)

def Heritage.owner (direct : Bool) : Record := .frame (if direct then 4 else 0)
def Heritage.answer (p : Heritage) (direct : Bool) := literal (if direct then p.inside else p.outside)

theorem chosen (p : Heritage) (strict direct : Bool) :
    Resolved (p.environment.enter 6 direct) strict "x" (Heritage.owner direct)
      (p.answer direct) p.environment.heap := by
  apply lookupValue_iff.mp
  cases direct <;> rfl

theorem preserved (p : Heritage) (strict : Bool) :
    (p.environment.enter 6 true).receiver = globalThis ∧
    eval strict .identifier (p.environment.enter 6 true) =
      some (literal p.inside,p.environment.enter 6 true) ∧
    eval strict .identifier (p.environment.enter 6 false) =
      some (literal p.outside,p.environment.enter 6 false) :=
  ⟨rfl,rfl,rfl⟩

def identified (c : Call) (flag : Bool) :=
  match decode c.text with
  | some (.body d .identifier) => decide (d = flag)
  | _ => false

theorem identified_iff {c flag} : identified c flag = true ↔ c.typed flag .identifier := by
  unfold identified Call.typed
  cases h : decode c.text with
  | none => exact ⟨nofun,nofun⟩
  | some unit =>
    obtain ⟨d,q,shape,_⟩ := decoded h
    cases shape
    cases q <;> simp only [decide_eq_true_eq,Option.some.injEq,EvalResult.Decoded.body.injEq,
      and_true] <;> exact ⟨nofun,nofun⟩

def output (caller directive : Bool) (s : State) (c : Call) (name : String) :
    Option State := do
  guard (identified c directive)
  let (v,t) ← invoke s caller c.route c.text
  t.update name v

def Wrote (caller directive : Bool) (s : State) (c : Call) (name : String) (t : State) :=
  c.typed directive .identifier ∧ ∃ v u,
    Applied s caller c.route c.text v u ∧ u.update name v = some t

theorem output_iff {caller directive s c name t} :
    output caller directive s c name = some t ↔ Wrote caller directive s c name t := by
  constructor
  · intro ok
    obtain ⟨_,code,ok⟩ := unpack ok
    obtain ⟨⟨v,u⟩,ran,wrote⟩ := unpack ok
    exact ⟨identified_iff.mp (ScopeEval.allowed code),v,u,invoke_iff.mp ran,wrote⟩
  · rintro ⟨code,v,u,ran,wrote⟩
    have code := identified_iff.mpr code
    exact repack (show _ = some () by simp [guard,code]) (repack (invoke_iff.mpr ran) wrote)

def restoreGlobal (s : State) : State := {s with chain := s.outer}

def heritage (caller : Bool) (p : Heritage) : Option State := do
  let s ← output caller false p.environment p.nonStrict "actualNonStrict"
  let u ← output caller true s p.strict "actualStrict"
  let t := restoreGlobal u
  guard (t.slot "actualNonStrict" = some (.data (literal p.first) true true false))
  guard (t.slot "actualStrict" = some (.data (literal p.last) true true false))
  guard (findCell 0 "x" t.heap.extra = some (literal p.outside))
  pure t

structure Inherited (caller : Bool) (p : Heritage) (t : State) : Prop where
  writes : ∃ s u, Wrote caller false p.environment p.nonStrict "actualNonStrict" s ∧
    Wrote caller true s p.strict "actualStrict" u ∧ t = restoreGlobal u
  nonStrict : t.slot "actualNonStrict" = some (.data (literal p.first) true true false)
  strict : t.slot "actualStrict" = some (.data (literal p.last) true true false)
  outer : findCell 0 "x" t.heap.extra = some (literal p.outside)

theorem heritage_iff {caller p t} :
    heritage caller p = some t ↔ Inherited caller p t := by
  constructor
  · intro ok
    obtain ⟨s,read,ok⟩ := unpack ok
    obtain ⟨u,strict,ok⟩ := unpack ok
    obtain ⟨_,x,ok⟩ := unpack ok
    obtain ⟨_,y,ok⟩ := unpack ok
    obtain ⟨_,restored,ok⟩ := unpack ok
    cases ok
    exact ⟨⟨s,u,output_iff.mp read,output_iff.mp strict,rfl⟩,
      ScopeEval.allowed x,ScopeEval.allowed y,ScopeEval.allowed restored⟩
  · rintro ⟨⟨s,u,read,strict,rfl⟩,x,y,z⟩
    exact repack (output_iff.mpr read) (repack (output_iff.mpr strict)
      (repack (show _ = some () by simp [guard,x]) (repack (show _ = some () by simp [guard,y])
        (repack (show _ = some () by simp [guard,z]) rfl))))

end JsProof.Test262.EvalScopes
