import Test262BufferWindow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferWindow.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers


open JsProof.Objects.Buffers.Lock JsProof.Objects.Buffers.Lock.Window
open JsProof.Test262.Runtime (Lexeme Tokens)


def before : Program := .detach true 7 1 3
def during : Program := .detach false 9 1 3
def species : Program := .species 8 2 3
def modify : Program := .modify 5 6 [1,2,3,4,5] 17 3
def grow : Program := .change ⟨6,9,8,9,4,2,[3,4],9⟩ none
def shrink : Program := .change ⟨7,9,6,5,5,3,[3,4],5⟩ (some ⟨3,3,5⟩)

def spell : Lexeme → String
  | .word s => s
  | .number n => toString n
  | .str s => "'" ++ String.ofList (s.map Char.ofNat) ++ "'"
  | .lp => "(" | .rp => ")" | .lb => "[" | .rb => "]" | .lc => "{" | .rc => "}"
  | .dot => "." | .colon => ":" | .semi => ";" | .comma => ","
  | .eq => "=" | .same => "===" | .plus => "+" | .minus => "-" | .both => "&&"
  | .star => "*" | .increment => "++" | .bang => "!"
  | _ => "@"

def printed (p : Program) := String.intercalate " " ((Read.terms p).map spell)

def decoded (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def tokenized (p : Program) : Tokens :=
  (Read.terms p).map (fun x => ⟨x,false⟩)

example : parse (tokenized before) = some before := by kernel_rfl
example : parse (tokenized during) = some during := by kernel_rfl
example : parse (tokenized grow) = some grow := by kernel_rfl
example : parse (tokenized shrink) = some shrink := by kernel_rfl
example : parse (tokenized species) = some species := by kernel_rfl
example : parse (tokenized modify) = some modify := by kernel_rfl
#guard decoded (printed before) = some before
#guard decoded (printed during) = some during
#guard decoded (printed grow) = some grow
#guard decoded (printed shrink) = some shrink
#guard decoded (printed modify) = some modify
#guard decoded (printed species) = some species
#guard (decoded ((printed shrink).replace "RangeError" "TypeError")).isNone
#guard (decoded ((printed during).replace "objStart , objEnd" "objEnd , objStart")).isNone
#guard (decoded ((printed modify).replace "new view after resize" "before")).isNone
#guard (decoded ((printed before).replace "return 1" "return\n1")).isNone
#guard (decoded ((printed species).replace "return arrayBuffer" "return\narrayBuffer")).isNone
#guard (decoded ((printed grow).replace "source . resize" "dest . resize")).isNone
#guard (decoded ((printed shrink).replace "source . byteLength" "dest . byteLength")).isNone
#guard (decoded ((printed modify) ++ "source . resize ( 8 ) ;")).isNone

example : approved true before = true := by kernel_rfl
example : approved true during = true := by kernel_rfl
example : approved true modify = true := by kernel_rfl
example : approved true shrink = true := by kernel_rfl
example : approved false grow = true := by kernel_rfl
example : approved false species = true := by kernel_rfl
example : approved false before = false := by kernel_rfl
example : approved true species = false := by kernel_rfl
example : check (.species 8 1 4) = false := by kernel_rfl
example : check (.species 4 1 2) = false := by kernel_rfl
example : check (.change ⟨6,9,8,9,4,2,[5,6],9⟩ none) = false := by kernel_rfl
example : check (.change ⟨6,9,8,9,4,2,[3,4],8⟩ none) = false := by kernel_rfl
example : check (.change ⟨7,9,6,5,5,3,[3,4],5⟩ (some ⟨4,3,5⟩)) = false := by kernel_rfl
example : check (.modify 3 6 [1,2,3] 19 7) = false := by kernel_rfl
example : check (.modify 3 6 [19,2,3] 19 2) = false := by kernel_rfl

def state : World := ⟨DataViews.zeros,[]⟩
def watched : Hook World := callback [.start,.detach] (.ofNat 1)
def endValue : Hook World := callback [.stop] (.ofNat 1)
def fail : Hook World := fun b s => some (.error (.raised .undef),b,{s with log := s.log ++ [.stop]})

example : finish ⟨.array 5 none,false⟩ ⟨8,6⟩ = some (.error .range) := by kernel_rfl
example : finish ⟨.detached none,false⟩ ⟨8,6⟩ = some (.error .detached) := by kernel_rfl
example : finish ⟨.array 6 none,false⟩ ⟨8,6⟩ = some (.ok ⟨8,0⟩) := by kernel_rfl
example : finish ⟨.shared 5 none,false⟩ ⟨8,6⟩ = none := by kernel_rfl
example : slice (Lock.receiver 8 none) watched endValue state =
    some (.error .detached,⟨.detached none,false⟩,
      ⟨DataViews.zeros,[.start,.detach,.stop]⟩) := by kernel_rfl
example : slice (Lock.receiver 8 none) watched fail state =
    some (.error (.raised .undef),⟨.detached none,false⟩,
      ⟨DataViews.zeros,[.start,.detach,.stop]⟩) := by kernel_rfl
example : slice (Lock.receiver 8 none) fail watched state =
    some (.error (.raised .undef),Lock.receiver 8 none,⟨DataViews.zeros,[.stop]⟩) :=
  by kernel_rfl
example : slice ⟨.detached none,false⟩ watched fail state =
    some (.error .detached,⟨.detached none,false⟩,state) := by kernel_rfl
example : slice ⟨.array 7 none,true⟩ omitted omitted () =
    some (.ok ⟨0,7⟩,⟨.array 7 none,true⟩,()) := by kernel_rfl


end JsProof.Test262.BufferWindow.Tests

#print axioms JsProof.Objects.Buffers.Lock.Window.Bounds
#print axioms JsProof.Objects.Buffers.Lock.Window.Bounds.view
#print axioms JsProof.Objects.Buffers.Lock.Window.bounds
#print axioms JsProof.Objects.Buffers.Lock.Window.agreed
#print axioms JsProof.Objects.Buffers.Lock.Window.defaults
#print axioms JsProof.Objects.Buffers.Lock.Window.clamped
#print axioms JsProof.Objects.Buffers.Lock.Window.Result
#print axioms JsProof.Objects.Buffers.Lock.Window.finish
#print axioms JsProof.Objects.Buffers.Lock.Window.Finished
#print axioms JsProof.Objects.Buffers.Lock.Window.finish_iff
#print axioms JsProof.Objects.Buffers.Lock.Window.still_outside
#print axioms JsProof.Objects.Buffers.Lock.Window.Finished.available
#print axioms JsProof.Objects.Buffers.Lock.Window.target
#print axioms JsProof.Objects.Buffers.Lock.Window.created
#print axioms JsProof.Objects.Buffers.Lock.Window.Finished.copies
#print axioms JsProof.Objects.Buffers.Lock.Window.Hook
#print axioms JsProof.Objects.Buffers.Lock.Window.Outcome
#print axioms JsProof.Objects.Buffers.Lock.Window.refusal
#print axioms JsProof.Objects.Buffers.Lock.Window.slice
#print axioms JsProof.Objects.Buffers.Lock.Window.Sliced
#print axioms JsProof.Objects.Buffers.Lock.Window.slice_iff
#print axioms JsProof.Objects.Buffers.Lock.Window.Sliced.unique
#print axioms JsProof.Objects.Buffers.Lock.Window.no_callbacks
#print axioms JsProof.Objects.Buffers.Lock.Window.detached_first
#print axioms JsProof.Objects.Buffers.Lock.Window.Sliced.success
#print axioms JsProof.Objects.Buffers.Lock.Window.omitted
#print axioms JsProof.Objects.Buffers.Lock.Window.full
#print axioms JsProof.Test262.BufferWindow.Mark
#print axioms JsProof.Test262.BufferWindow.World
#print axioms JsProof.Test262.BufferWindow.resize
#print axioms JsProof.Test262.BufferWindow.resized
#print axioms JsProof.Test262.BufferWindow.action
#print axioms JsProof.Test262.BufferWindow.actions
#print axioms JsProof.Test262.BufferWindow.supplied
#print axioms JsProof.Test262.BufferWindow.callback
#print axioms JsProof.Test262.BufferWindow.heap
#print axioms JsProof.Test262.BufferWindow.ops
#print axioms JsProof.Test262.BufferWindow.callback_iff
#print axioms JsProof.Test262.BufferWindow.converted
#print axioms JsProof.Test262.BufferWindow.test
#print axioms JsProof.Test262.BufferWindow.test_iff
#print axioms JsProof.Test262.BufferWindow.matchesBytes
#print axioms JsProof.Test262.BufferWindow.Viewed
#print axioms JsProof.Test262.BufferWindow.viewed_iff
#print axioms JsProof.Test262.BufferWindow.Viewed.index
#print axioms JsProof.Test262.BufferWindow.Preserves
#print axioms JsProof.Test262.BufferWindow.Viewed.stable
#print axioms JsProof.Test262.BufferWindow.write_preserves
#print axioms JsProof.Test262.BufferWindow.resize_preserves
#print axioms JsProof.Test262.BufferWindow.same_after_changes
#print axioms JsProof.Test262.BufferWindow.Custom.install
#print axioms JsProof.Test262.BufferWindow.Custom.configured
#print axioms JsProof.Test262.BufferWindow.Custom.configured_species
#print axioms JsProof.Test262.BufferWindow.Custom.label
#print axioms JsProof.Test262.BufferWindow.Custom.argument
#print axioms JsProof.Test262.BufferWindow.Custom.invoke
#print axioms JsProof.Test262.BufferWindow.Custom.Rejected
#print axioms JsProof.Test262.BufferWindow.Custom.invoke_iff
#print axioms JsProof.Test262.BufferWindow.Custom.rejected_pair
#print axioms JsProof.Test262.BufferWindow.Machine
#print axioms JsProof.Test262.BufferWindow.Init
#print axioms JsProof.Test262.BufferWindow.Init.pattern
#print axioms JsProof.Test262.BufferWindow.begin
#print axioms JsProof.Test262.BufferWindow.Started
#print axioms JsProof.Test262.BufferWindow.begin_iff
#print axioms JsProof.Test262.BufferWindow.Started.stores
#print axioms JsProof.Test262.BufferWindow.Input
#print axioms JsProof.Test262.BufferWindow.Input.run
#print axioms JsProof.Test262.BufferWindow.Want
#print axioms JsProof.Test262.BufferWindow.resume
#print axioms JsProof.Test262.BufferWindow.invoke
#print axioms JsProof.Test262.BufferWindow.Invoked
#print axioms JsProof.Test262.BufferWindow.invoke_iff
#print axioms JsProof.Test262.BufferWindow.Invoked.copied
#print axioms JsProof.Test262.BufferWindow.Op
#print axioms JsProof.Test262.BufferWindow.overwrite
#print axioms JsProof.Test262.BufferWindow.overwritten
#print axioms JsProof.Test262.BufferWindow.altered
#print axioms JsProof.Test262.BufferWindow.step
#print axioms JsProof.Test262.BufferWindow.Stepped
#print axioms JsProof.Test262.BufferWindow.decided
#print axioms JsProof.Test262.BufferWindow.step_iff
#print axioms JsProof.Test262.BufferWindow.execute
#print axioms JsProof.Test262.BufferWindow.Steps
#print axioms JsProof.Test262.BufferWindow.execute_iff
#print axioms JsProof.Test262.BufferWindow.Change
#print axioms JsProof.Test262.BufferWindow.Again
#print axioms JsProof.Test262.BufferWindow.Program
#print axioms JsProof.Test262.BufferWindow.Program.init
#print axioms JsProof.Test262.BufferWindow.Program.helper
#print axioms JsProof.Test262.BufferWindow.moving
#print axioms JsProof.Test262.BufferWindow.Program.operations
#print axioms JsProof.Test262.BufferWindow.run
#print axioms JsProof.Test262.BufferWindow.Runs
#print axioms JsProof.Test262.BufferWindow.run_iff
#print axioms JsProof.Test262.BufferWindow.Runs.uniform
#print axioms JsProof.Test262.BufferWindow.Runs.unique
#print axioms JsProof.Test262.BufferWindow.lex
#print axioms JsProof.Test262.BufferWindow.Read.invoke
#print axioms JsProof.Test262.BufferWindow.Read.compare
#print axioms JsProof.Test262.BufferWindow.Read.trace
#print axioms JsProof.Test262.BufferWindow.Read.detach
#print axioms JsProof.Test262.BufferWindow.Read.basic
#print axioms JsProof.Test262.BufferWindow.Read.species
#print axioms JsProof.Test262.BufferWindow.Read.callback
#print axioms JsProof.Test262.BufferWindow.Read.detached
#print axioms JsProof.Test262.BufferWindow.Read.detaching
#print axioms JsProof.Test262.BufferWindow.Read.painted
#print axioms JsProof.Test262.BufferWindow.Read.resized
#print axioms JsProof.Test262.BufferWindow.Read.array
#print axioms JsProof.Test262.BufferWindow.Read.newView
#print axioms JsProof.Test262.BufferWindow.Read.readAgain
#print axioms JsProof.Test262.BufferWindow.Read.modify
#print axioms JsProof.Test262.BufferWindow.Read.shifts
#print axioms JsProof.Test262.BufferWindow.Read.namedArgs
#print axioms JsProof.Test262.BufferWindow.Read.again
#print axioms JsProof.Test262.BufferWindow.Read.change
#print axioms JsProof.Test262.BufferWindow.Read.terms
#print axioms JsProof.Test262.BufferWindow.Read.numbers
#print axioms JsProof.Test262.BufferWindow.Read.has
#print axioms JsProof.Test262.BufferWindow.Read.hint
#print axioms JsProof.Test262.BufferWindow.parse
#print axioms JsProof.Test262.BufferWindow.parsed
#print axioms JsProof.Test262.BufferWindow.succeeds
#print axioms JsProof.Test262.BufferWindow.check
#print axioms JsProof.Test262.BufferWindow.Effects
#print axioms JsProof.Test262.BufferWindow.succeeds_iff
#print axioms JsProof.Test262.BufferWindow.check_iff
#print axioms JsProof.Test262.BufferWindow.approved
#print axioms JsProof.Test262.BufferWindow.Verified
#print axioms JsProof.Test262.BufferWindow.verified
#print axioms JsProof.Test262.BufferWindow.Verified.replay
