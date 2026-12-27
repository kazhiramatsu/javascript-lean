import Test262DynamicStreamsPort
import Test262DynamicArgumentLoad
import Test262ModuleEffects
import Test262DynamicActiveRequest

/-!
Read the two successful dependencies using the live module evaluator. A third strict Module consists of a single throw of an unmodified string. Its body has to link and execute the throw before the top-level rejection can become observable. Paths are checked against distinct host graph entries, including the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Values
open Async (Outcome)
open Modules (File)
open DynamicArgument (Namespace Claim)
open Objects.Assign (bind_some_iff)

structure Paths where
  first : Text
  second : Text
  last : Text
  deriving Repr, DecidableEq

structure Results where
  first : Datum
  second : Datum
  reason : Text
  deriving Repr, DecidableEq

def Results.error (x : Results) : Async.Value := .scalar (.text x.reason)

def literal (path : Text) (s : DynamicActive.Batch) :=
  DynamicActive.capability (.literal path) ⟨false,false⟩ s

theorem submitted (path : Text) (s : DynamicActive.Batch) :
    literal path s =
      some (s.tasks.fresh,⟨s.tasks.alloc,
        s.requests ++ [⟨s.tasks.fresh,.literal path,path,[]⟩]⟩) ∧
    s.tasks.alloc.lookup s.tasks.fresh = some (.pending []) :=
  ⟨DynamicActive.dispatched _ _ _,s.tasks.allocated⟩

def exports (caller : String) (f : File) (d : Datum) :=
  (DynamicArgument.load caller f).any (fun m => Claim.agrees m ⟨"x",d⟩)

structure Exported (caller : String) (f : File) (d : Datum) (m : Namespace) : Prop where
  loaded : DynamicArgument.Loaded caller f m
  value : m.read "x" = some (.value (.scalar d))

theorem exported {caller f d} (h : exports caller f d = true) : ∃ m, Exported caller f d m := by
  unfold exports at h
  cases step : DynamicArgument.load caller f with
  | none => rw [step] at h; cases h
  | some m =>
    rw [step] at h
    exact ⟨m,DynamicArgument.loaded step,Claim.observed (m := m) (c := ⟨"x",d⟩) h⟩

def parseThrow (source : String) : Option Text := do
  let [⟨.word "throw",_⟩,⟨.str s,false⟩,⟨.semi,_⟩] ← Modules.tokenizeModule source | none
  return s

theorem throwText {source message} (read : parseThrow source = some message) :
    ∃ line ending, Runtime.Lex.Scanned false true (bytes source)
      [⟨.word "throw",line⟩,⟨.str message,false⟩,⟨.semi,ending⟩] := by
  unfold parseThrow at read
  obtain ⟨ts,scan,read⟩ := bind_some_iff.mp read
  split at read <;> try contradiction
  cases read
  exact ⟨_,_,Modules.tokenized scan⟩

-- The only executable instruction in this closed module is a throw.
-- It has no declarations, imports or exports to add to its projection.
structure Thrower where
  name : String
  message : Text

def throwing : ModuleEffects.Model Thrower Text (Option Text) :=
  ⟨fun f => ⟨f.name,[]⟩,fun f => [f.message],fun _ => none,
   fun _ _ current text => if current.isNone then some (some text) else none⟩

def failure (name : String) (message : Text) :=
  ModuleEffects.complete throwing [⟨name,message⟩] name

def poison (caller : String) (f : File) (reason : Text) :=
  (DynamicArgument.host caller f).valid f.name &&
    decide (parseThrow f.source = some reason) &&
    decide (failure f.name reason = some (some reason))

structure Thrown (caller : String) (f : File) (reason : Text) : Prop where
  valid : (DynamicArgument.host caller f).valid f.name = true
  parsed : parseThrow f.source = some reason
  raised : ModuleEffects.Evaluated throwing [⟨f.name,reason⟩] f.name (some reason)
  rejection : awaitResult .loader false (.rejected (.scalar (.text reason))) =
    some (.rejected (.scalar (.text reason)))

theorem thrown {caller f reason} (ok : poison caller f reason = true) : Thrown caller f reason := by
  rw [poison,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.1,of_decide_eq_true ok.1.2,ModuleEffects.complete_sound _ (of_decide_eq_true ok.2),
    awaited rfl _ _⟩

def dependencies (caller : String) (a b c : File) (paths : Paths) (x : Results) :=
  Modules.distinct [caller,a.name,b.name,c.name] &&
    decide (Modules.Parse.ascii paths.first = some a.name) &&
    decide (Modules.Parse.ascii paths.second = some b.name) &&
    decide (Modules.Parse.ascii paths.last = some c.name) &&
    exports caller a x.first && exports caller b x.second && poison caller c x.reason

structure Graph (caller : String) (a b c : File) (paths : Paths) (x : Results) : Prop where
  unique : Modules.distinct [caller,a.name,b.name,c.name] = true
  left : Modules.Parse.ascii paths.first = some a.name
  right : Modules.Parse.ascii paths.second = some b.name
  bad : Modules.Parse.ascii paths.last = some c.name
  first : ∃ m, Exported caller a x.first m
  second : ∃ m, Exported caller b x.second m
  last : Thrown caller c x.reason

theorem graph {caller a b c paths x} (ok : dependencies caller a b c paths x = true) :
    Graph caller a b c paths x := by
  rw [dependencies,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨distinct,one⟩,two⟩,three⟩,l⟩,r⟩,last⟩ := ok
  exact ⟨distinct,of_decide_eq_true one,of_decide_eq_true two,of_decide_eq_true three,
    exported l,exported r,thrown last⟩

end JsProof.Test262.DynamicStreams
