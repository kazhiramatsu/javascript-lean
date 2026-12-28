import Test262TemplateValues
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateValues.Tests


open GeneratorMeta (ascii)
def accepts (s : String) : Bool :=
  match lex s with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def tag (str cooked raw : String) :=
  "var calls=0;(function(s){calls++;assert.sameValue(s[1]," ++ cooked ++
  ");assert.sameValue(s.raw[1]," ++ raw ++ ");})`a${7}" ++ str ++
  "${8}`;assert.sameValue(calls,1);"

def bad := "(strs=>{assert.sameValue(strs[0],undefined);" ++
  "assert.sameValue(strs.raw[0],'\\\\xZ');})`\\xZ`;"

example : accepts (tag "\\u{1F642}" "'🙂'" "'\\\\u{1F642}'") = true := by kernel_rfl
example : accepts bad = true := by kernel_rfl

example : accepts (tag "x" "'y'" "'x'") = false := by kernel_rfl
example : accepts (tag "\\0" "'\\0'" "'\\\\0'") = true := by kernel_rfl
example : accepts (tag "\\uD900" "'\\uD900'" "'\\\\uD900'") = true := by kernel_rfl
example : accepts (tag "\r\n\n\r" "'\\n\\n\\n'" "'\\n\\n\\n'") = true := by kernel_rfl
example : accepts (tag "\\\r\n" "''" "'\\\\\\n'") = true := by kernel_rfl
example : accepts (tag "\\\u2028" "''" "'\\\\\\u2028'") = true := by kernel_rfl
example : accepts (tag "\\\u2029" "''" "'\\\\\\u2029'") = true := by kernel_rfl
example : accepts (tag "\\`" "'`'" "'\\\\`'") = true := by kernel_rfl
example : accepts (tag "\\${0}" "'${0}'" "'\\\\${0}'") = true := by kernel_rfl
example : accepts (tag "\\xZ" "undefined" "'\\\\xZ'") = true := by kernel_rfl
example : accepts "assert.sameValue(`\\xZ`,undefined);" = false := by kernel_rfl
example : accepts "assert.sameValue(`\\u{110000}`,'');" = false := by kernel_rfl
example : accepts "assert.sameValue(`\\u{10FFFF}`,'\\uDBFF\\uDFFF');" = true := by kernel_rfl
example : accepts (bad ++ "false;") = false := by kernel_rfl
example : accepts "assert.sameValue(eval('`\\u180Ex`'),'\\u180Ex');" = true := by kernel_rfl
example : accepts "assert.sameValue(eval('`x`;y'),'x');" = false := by kernel_rfl
example : accepts "assert.sameValue(eval('`x`'),'y');" = false := by kernel_rfl
example : accepts "assert.sameValue(`x${1`,'x');" = false := by kernel_rfl

def x : Segment := ⟨none,ascii "\\1"⟩
def y : Segment := ⟨some [0],[92,48]⟩
def one := Template.start.create (site 0) Template.base [x]
example : Template.request one.2 (site 0) Template.base [x] = some one := by rfl
example : Template.request one.2 (site 0) Template.base [y] = none := by rfl
example : Template.request one.2 (site 0) 9 [x] = none := by rfl
example : Template.request one.2 (site 1) Template.base [x] =
    some (one.2.create (site 1) Template.base [x]) := by rfl
example : Template.request one.2 ⟨0,1,0⟩ Template.base [x] =
    some (one.2.create ⟨0,1,0⟩ Template.base [x]) := by rfl
example : Template.request Template.start (site 0) Template.base [] = none := by rfl
example : (Template.cooked Template.base [x] 3).own (Objects.Assign.indexKey 0) =
    some (.data .undef false true false) := by rfl
example : (Template.raw Template.base [x]).own (Objects.Assign.indexKey 0) =
    some (.data x.spelling false true false) := by rfl


end JsProof.Test262.TemplateValues.Tests

#print axioms JsProof.Test262.TemplateValues.Input
#print axioms JsProof.Test262.TemplateValues.Segment
#print axioms JsProof.Test262.TemplateValues.Segment.empty
#print axioms JsProof.Test262.TemplateValues.Segment.append
#print axioms JsProof.Test262.TemplateValues.Segment.valid
#print axioms JsProof.Test262.TemplateValues.Segment.Valid
#print axioms JsProof.Test262.TemplateValues.valid_text
#print axioms JsProof.Test262.TemplateValues.segment_valid
#print axioms JsProof.Test262.TemplateValues.append_valid
#print axioms JsProof.Test262.TemplateValues.invalid_left
#print axioms JsProof.Test262.TemplateValues.invalid_right
#print axioms JsProof.Test262.TemplateValues.Segment.value
#print axioms JsProof.Test262.TemplateValues.Segment.spelling
#print axioms JsProof.Test262.TemplateValues.rawEscape
#print axioms JsProof.Test262.TemplateValues.invalidStart
#print axioms JsProof.Test262.TemplateValues.character
#print axioms JsProof.Test262.TemplateValues.bad_escape
#print axioms JsProof.Test262.TemplateValues.line_ends
#print axioms JsProof.Test262.TemplateValues.line_continuation
#print axioms JsProof.Test262.TemplateValues.Stop
#print axioms JsProof.Test262.TemplateValues.Piece
#print axioms JsProof.Test262.TemplateValues.endMark
#print axioms JsProof.Test262.TemplateValues.unit
#print axioms JsProof.Test262.TemplateValues.sectionAt
#print axioms JsProof.Test262.TemplateValues.Section
#print axioms JsProof.Test262.TemplateValues.sound
#print axioms JsProof.Test262.TemplateValues.Section.read
#print axioms JsProof.Test262.TemplateValues.Section.valid
#print axioms JsProof.Test262.TemplateValues.Section.shorter
#print axioms JsProof.Test262.TemplateValues.sectionText
#print axioms JsProof.Test262.TemplateValues.section_iff
#print axioms JsProof.Test262.TemplateValues.Section.unique
#print axioms JsProof.Test262.TemplateValues.Scanner.start
#print axioms JsProof.Test262.TemplateValues.Scanner.invalid
#print axioms JsProof.Test262.TemplateValues.Scanner.boundary
#print axioms JsProof.Test262.TemplateValues.Scanner.emit
#print axioms JsProof.Test262.TemplateValues.Scanner.Stack
#print axioms JsProof.Test262.TemplateValues.Scanner.resume
#print axioms JsProof.Test262.TemplateValues.Scanner.depth
#print axioms JsProof.Test262.TemplateValues.Scanner.ordinary
#print axioms JsProof.Test262.TemplateValues.Scanner.marker
#print axioms JsProof.Test262.TemplateValues.Scanner.scan
#print axioms JsProof.Test262.TemplateValues.Scanner.Scanned
#print axioms JsProof.Test262.TemplateValues.Scanner.scan_sound
#print axioms JsProof.Test262.TemplateValues.lex
#print axioms JsProof.Test262.TemplateValues.scanned
#print axioms JsProof.Test262.TemplateValues.Read.segment
#print axioms JsProof.Test262.TemplateValues.Read.emitted
#print axioms JsProof.Test262.TemplateValues.Read.simple
#print axioms JsProof.Test262.TemplateValues.Read.simple_iff
#print axioms JsProof.Test262.TemplateValues.Template.Parts
#print axioms JsProof.Test262.TemplateValues.Template.contents
#print axioms JsProof.Test262.TemplateValues.Template.cells
#print axioms JsProof.Test262.TemplateValues.Template.raw
#print axioms JsProof.Test262.TemplateValues.Template.cooked
#print axioms JsProof.Test262.TemplateValues.Template.raw_ne_index
#print axioms JsProof.Test262.TemplateValues.Template.length
#print axioms JsProof.Test262.TemplateValues.Template.atIndex
#print axioms JsProof.Test262.TemplateValues.Template.in_bounds
#print axioms JsProof.Test262.TemplateValues.Template.item
#print axioms JsProof.Test262.TemplateValues.Template.item_iff
#print axioms JsProof.Test262.TemplateValues.Template.cell
#print axioms JsProof.Test262.TemplateValues.Template.index
#print axioms JsProof.Test262.TemplateValues.Template.allocate
#print axioms JsProof.Test262.TemplateValues.Template.Live
#print axioms JsProof.Test262.TemplateValues.Template.created
#print axioms JsProof.Test262.TemplateValues.Template.frozen
#print axioms JsProof.Test262.TemplateValues.Template.Live.get
#print axioms JsProof.Test262.TemplateValues.Template.Live.readonly
#print axioms JsProof.Test262.TemplateValues.Template.Site
#print axioms JsProof.Test262.TemplateValues.Template.Entry
#print axioms JsProof.Test262.TemplateValues.Template.Registry
#print axioms JsProof.Test262.TemplateValues.Template.find
#print axioms JsProof.Test262.TemplateValues.Template.State
#print axioms JsProof.Test262.TemplateValues.Template.start
#print axioms JsProof.Test262.TemplateValues.Template.base
#print axioms JsProof.Test262.TemplateValues.Template.State.Valid
#print axioms JsProof.Test262.TemplateValues.Template.initial
#print axioms JsProof.Test262.TemplateValues.Template.State.create
#print axioms JsProof.Test262.TemplateValues.Template.request
#print axioms JsProof.Test262.TemplateValues.Template.Request
#print axioms JsProof.Test262.TemplateValues.Template.request_iff
#print axioms JsProof.Test262.TemplateValues.Template.Request.recorded
#print axioms JsProof.Test262.TemplateValues.Template.Request.others
#print axioms JsProof.Test262.TemplateValues.Template.Request.preserves
#print axioms JsProof.Test262.TemplateValues.Template.Request.live
#print axioms JsProof.Test262.TemplateValues.Template.Request.valid
#print axioms JsProof.Test262.TemplateValues.Template.Request.repeat
#print axioms JsProof.Test262.TemplateValues.Template.Request.fresh_id
#print axioms JsProof.Test262.TemplateValues.Template.independent
#print axioms JsProof.Test262.TemplateValues.Literal
#print axioms JsProof.Test262.TemplateValues.Literal.parts
#print axioms JsProof.Test262.TemplateValues.Literal.arguments
#print axioms JsProof.Test262.TemplateValues.Literal.size
#print axioms JsProof.Test262.TemplateValues.Read.remaining
#print axioms JsProof.Test262.TemplateValues.Read.literal
#print axioms JsProof.Test262.TemplateValues.Read.More
#print axioms JsProof.Test262.TemplateValues.Read.more_sound
#print axioms JsProof.Test262.TemplateValues.Read.literal_sound
#print axioms JsProof.Test262.TemplateValues.Read.atom
#print axioms JsProof.Test262.TemplateValues.Field
#print axioms JsProof.Test262.TemplateValues.Observation
#print axioms JsProof.Test262.TemplateValues.Field.eval
#print axioms JsProof.Test262.TemplateValues.Observation.check
#print axioms JsProof.Test262.TemplateValues.Tag
#print axioms JsProof.Test262.TemplateValues.Tag.check
#print axioms JsProof.Test262.TemplateValues.Tag.Checked
#print axioms JsProof.Test262.TemplateValues.comparisons
#print axioms JsProof.Test262.TemplateValues.Tag.check_iff
#print axioms JsProof.Test262.TemplateValues.Access
#print axioms JsProof.Test262.TemplateValues.Access.project
#print axioms JsProof.Test262.TemplateValues.access_iff
#print axioms JsProof.Test262.TemplateValues.site
#print axioms JsProof.Test262.TemplateValues.Ready
#print axioms JsProof.Test262.TemplateValues.ready
#print axioms JsProof.Test262.TemplateValues.progress
#print axioms JsProof.Test262.TemplateValues.Invoked
#print axioms JsProof.Test262.TemplateValues.invoke_iff
#print axioms JsProof.Test262.TemplateValues.CallsAll
#print axioms JsProof.Test262.TemplateValues.all_iff
#print axioms JsProof.Test262.TemplateValues.CallsAll.leaves_ready
#print axioms JsProof.Test262.TemplateValues.Counter
#print axioms JsProof.Test262.TemplateValues.Counter.name
#print axioms JsProof.Test262.TemplateValues.Counter.zero
#print axioms JsProof.Test262.TemplateValues.Counter.one
#print axioms JsProof.Test262.TemplateValues.Counter.reset
#print axioms JsProof.Test262.TemplateValues.Counter.increment
#print axioms JsProof.Test262.TemplateValues.Counter.once
#print axioms JsProof.Test262.TemplateValues.Counter.Sequence
#print axioms JsProof.Test262.TemplateValues.Counter.Sequence.callsOnly
#print axioms JsProof.Test262.TemplateValues.Counter.withCounter
#print axioms JsProof.Test262.TemplateValues.Counter.counted
#print axioms JsProof.Test262.TemplateValues.Eval.asString
#print axioms JsProof.Test262.TemplateValues.Eval.contents
#print axioms JsProof.Test262.TemplateValues.Eval.Parsed
#print axioms JsProof.Test262.TemplateValues.Eval.parsed
#print axioms JsProof.Test262.TemplateValues.Eval.engine
#print axioms JsProof.Test262.TemplateValues.Eval.initial
#print axioms JsProof.Test262.TemplateValues.Eval.resolved
#print axioms JsProof.Test262.TemplateValues.Eval.performs
#print axioms JsProof.Test262.TemplateValues.Basic
#print axioms JsProof.Test262.TemplateValues.Basic.check
#print axioms JsProof.Test262.TemplateValues.Basic.Observed
#print axioms JsProof.Test262.TemplateValues.Basic.check_iff
#print axioms JsProof.Test262.TemplateValues.Program
#print axioms JsProof.Test262.TemplateValues.trailing
#print axioms JsProof.Test262.TemplateValues.Trailing
#print axioms JsProof.Test262.TemplateValues.trailing_iff
#print axioms JsProof.Test262.TemplateValues.check
#print axioms JsProof.Test262.TemplateValues.Effects
#print axioms JsProof.Test262.TemplateValues.nonempty
#print axioms JsProof.Test262.TemplateValues.check_iff
#print axioms JsProof.Test262.TemplateValues.Read.plain
#print axioms JsProof.Test262.TemplateValues.Read.evaluated
#print axioms JsProof.Test262.TemplateValues.Read.field
#print axioms JsProof.Test262.TemplateValues.Read.expected
#print axioms JsProof.Test262.TemplateValues.Read.observation
#print axioms JsProof.Test262.TemplateValues.Read.assertions
#print axioms JsProof.Test262.TemplateValues.Read.callback
#print axioms JsProof.Test262.TemplateValues.Read.arrow
#print axioms JsProof.Test262.TemplateValues.Read.arrows
#print axioms JsProof.Test262.TemplateValues.Read.argument
#print axioms JsProof.Test262.TemplateValues.Read.block
#print axioms JsProof.Test262.TemplateValues.Read.blocks
#print axioms JsProof.Test262.TemplateValues.Read.counter
#print axioms JsProof.Test262.TemplateValues.Read.counted
#print axioms JsProof.Test262.TemplateValues.Read.script
#print axioms JsProof.Test262.TemplateValues.parse
#print axioms JsProof.Test262.TemplateValues.parse_iff
#print axioms JsProof.Test262.TemplateValues.Pass
#print axioms JsProof.Test262.TemplateValues.pass_both
#print axioms JsProof.Test262.TemplateValues.replay
#print axioms JsProof.Test262.TemplateValues.Pass.source
