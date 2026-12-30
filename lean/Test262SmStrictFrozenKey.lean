import Test262SmStrictFrozenRead

/-!
Use the ordinary global object environment for the captured counter. The only admitted ToPropertyKey path checks @@toPrimitive first, then calls p.toString with p as receiver and no arguments. Its string result avoids a second candidate method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictFrozen
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

open SmStrictWrites (Store calls arithmetic)
open Objects.Compound
open JsProof.Test262.Compound.ArithmeticNumber (sum)

def lookup (h : Store) (i : Nat) (k : Key) : Option V := do
  match ← Objects.search h i k h.nodes.length with
  | none => pure .undef
  | some ⟨_,.data v ..⟩ => pure v
  | _ => none

theorem fetched {h i k v} (ok : lookup h i k = some v) :
    Objects.get calls h i k (.object i) h.nodes.length = some (.normal v,h) := by
  obtain ⟨hit,s,ok⟩ := unpack ok
  rw [Objects.get,s]
  cases hit with
  | none => cases ok;rfl
  | some d =>
    obtain ⟨j,e⟩ := d
    cases e <;> cases ok;rfl

def context (strict : Bool) : Env.Context Unit :=
  ⟨ascii "hits",strict,0,calls,fun _ _ => none,fun _ _ _ => none,fun h => (.undef,h)⟩

def action (strict : Bool) : Objects.Update.Actions Unit (Option Env.Record) Env.Record :=
  let c := context strict
  ⟨fun h => Env.resolve c h [.object g false],Env.read c,arithmetic,sum,Env.write c⟩

def post : Operation := ⟨.inc,.after⟩

def method (outer : Bool) (s : Text) (h : Store) (fn this : V) (args : List V) :
    Option (Outcome Unit V) := do
  guard (decide (fn = .object f ∧ this = .object pId ∧ args = []))
  let (.normal _,t) ← Objects.Update.run (action outer) post h | none
  pure (.normal (.primitive (.text s)),t)

def ops (outer : Bool) (s : Text) : Conversion.Operations Unit where
  get h i k := Objects.get calls h i k (.object i) h.nodes.length
  callable _ x := decide (x = .object f)
  call := method outer s

def convert (outer : Bool) (s : Text) (h : Store) (x : V) :=
  chain (Conversion.Exotic.run (ops outer s) sym h (some .string) x) fun p t => do
    let .primitive (.text text) := p | none
    pure (.normal (Key.string text),t)

def props (outer : Bool) (s : Text) : Property.Hooks Unit :=
  ⟨SmStrictWrites.realm,calls,convert outer s⟩

def hooks (outer : Bool) (s : Text) : Deletion.Hooks Unit Unit :=
  ⟨props outer s,fun h => (.undef,h),fun _ _ _ => none⟩

structure Effects (outer : Bool) (h t : Store) : Prop where
  subject : lookup h g (key "p") = some (.object pId)
  missing : lookup h pId (.symbol sym) = some .undef
  first : lookup h pId Conversion.toStringKey = some (.object f)
  increment : ∃ old, Objects.Update.Executes (action outer) post h (.normal old,t)

theorem Effects.once {outer h t} (a : Effects outer h t) (s : Text) :
    (ops outer s).call h (.object f) (.object pId) [] = some (.normal (.primitive (.text s)),t) ∧
      Conversion.Exotic.Converts (ops outer s) sym h (some .string) (.object pId)
        (.normal (.primitive (.text s)),t) ∧
      convert outer s h (.object pId) = some (.normal (.string s),t) := by
  obtain ⟨old,inc⟩ := a.increment
  have called : (ops outer s).call h (.object f) (.object pId) [] =
      some (.normal (.primitive (.text s)),t) :=
    repack (x:=()) rfl (repack (Objects.Update.run_iff.mpr inc) rfl)
  have path : Conversion.Exotic.Converts (ops outer s) sym h (some .string) (.object pId)
      (.normal (.primitive (.text s)),t) := by
    refine Conversion.Exotic.FromObject.fallback (fetched a.missing) rfl ?_
    refine Conversion.Ordinary.immediate ?_
    exact Conversion.Attempts.called (fetched a.first) rfl called
  refine ⟨called,path,?_⟩
  unfold convert chain
  rw [Conversion.Exotic.run_iff.mpr path];rfl

theorem Effects.incremented {outer h t} (a : Effects outer h t) :
    ∃ old next, Objects.Update.adjust sum .inc old = some next ∧
      Objects.Update.Executes (action outer) post h (.normal old,t) := by
  obtain ⟨v,up⟩ := a.increment
  obtain ⟨_,_,_,_,_,old,_,next,_,_,_,adj,_,keep⟩ := Objects.Update.normal_iff.mp up
  change old = v at keep
  exact ⟨old,next,adj,keep.symm ▸ up⟩

end JsProof.Test262.SmStrictFrozen
