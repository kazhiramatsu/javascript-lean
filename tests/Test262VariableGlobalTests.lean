import Test262VariableGlobal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.VariableGlobal.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


def fail := "{throw new Test262Error('miss');}"

def loop := "var enumed;for(var __prop in this){if(__prop==='w')enumed=true;}" ++
  "if(!(enumed))" ++ fail ++ "var w;"

theorem enumerates : accepted .both loop = true := by kernel_rfl

def numericInput (binding : String) :=
  "try{tmp=tmp;}catch(e)" ++ fail ++ "var " ++ binding ++
  "=5;if(tmp!==5){throw new Test262Error('bad'+tmp);}"

theorem escaped : accepted .both (numericInput "\\u0074\\u006d\\u0070") = true := by kernel_rfl

theorem escaped_prefix : accepted .both (numericInput "\\u{74}mp") = true := by kernel_rfl

theorem missing_identifier : accepted .both (numericInput "\\u0074\\u006c\\u0070") = false :=
  by kernel_rfl

theorem no_reserved : accepted .both (numericInput "\\u0069f") = false := by kernel_rfl

theorem no_split :
    accepted .both ("try{tmp=tmp;}catch(e)" ++ fail ++
      "var\\u0074mp=5;if(tmp!==5){throw new Test262Error('bad'+tmp);}") = false :=
  by kernel_rfl

theorem not_looped :
    accepted .both ("var enumed;for(var __prop in this){if(__prop==='z')enumed=true;}" ++
      "if(!(enumed))" ++ fail ++ "var w;") = false := by kernel_rfl

def aliasInput (left right : String) :=
  "this['a']='x';if(this['a']!=='" ++ left ++ "'){throw new Test262Error('bad'+this['a']);}" ++
    "if(a!=='" ++ right ++ "'){throw new Test262Error('bad'+a);}var a;"

theorem accesses : accepted .both (aliasInput "x" "x") = true := by kernel_rfl
theorem property_differs : accepted .both (aliasInput "y" "x") = false := by kernel_rfl
theorem binding_differs : accepted .both (aliasInput "x" "y") = false := by kernel_rfl

def deletionInput (operator : String) :=
  "if(delete(a))" ++ fail ++ "if(delete(this['a']))" ++ fail ++
    "var a;var a='v';if(delete(a)" ++ operator ++ "delete(this['a']))" ++ fail ++
    "if((a!=='v')|(this['a']!=='v'))" ++ fail

theorem delete_denied : accepted .sloppy (deletionInput "|") = true := by kernel_rfl
theorem no_short_circuit : accepted .sloppy (deletionInput "||") = false := by kernel_rfl
theorem no_strict_deletion : accepted .both (deletionInput "|") = false := by kernel_rfl

end JsProof.Test262.VariableGlobal.Tests

#print axioms JsProof.Test262.VariableGlobal.Reference
#print axioms JsProof.Test262.VariableGlobal.Reference.target
#print axioms JsProof.Test262.VariableGlobal.global
#print axioms JsProof.Test262.VariableGlobal.store
#print axioms JsProof.Test262.VariableGlobal.value
#print axioms JsProof.Test262.VariableGlobal.write
#print axioms JsProof.Test262.VariableGlobal.world
#print axioms JsProof.Test262.VariableGlobal.erase
#print axioms JsProof.Test262.VariableGlobal.same_target
#print axioms JsProof.Test262.VariableGlobal.identical
#print axioms JsProof.Test262.VariableGlobal.descriptor
#print axioms JsProof.Test262.VariableGlobal.descriptor_after
#print axioms JsProof.Test262.VariableGlobal.writes
#print axioms JsProof.Test262.VariableGlobal.reads
#print axioms JsProof.Test262.VariableGlobal.nonconfigurable
#print axioms JsProof.Test262.VariableGlobal.duplicate
#print axioms JsProof.Test262.VariableGlobal.roundtrip
#print axioms JsProof.Test262.VariableGlobal.marker
#print axioms JsProof.Test262.VariableGlobal.cursor
#print axioms JsProof.Test262.VariableGlobal.attributes
#print axioms JsProof.Test262.VariableGlobal.declared
#print axioms JsProof.Test262.VariableGlobal.changed
#print axioms JsProof.Test262.VariableGlobal.writable
#print axioms JsProof.Test262.VariableGlobal.visit
#print axioms JsProof.Test262.VariableGlobal.Marked
#print axioms JsProof.Test262.VariableGlobal.mark
#print axioms JsProof.Test262.VariableGlobal.preserved
#print axioms JsProof.Test262.VariableGlobal.visible
#print axioms JsProof.Test262.VariableGlobal.ambient_once
#print axioms JsProof.Test262.VariableGlobal.keys
#print axioms JsProof.Test262.VariableGlobal.iterate
#print axioms JsProof.Test262.VariableGlobal.enumerated
#print axioms JsProof.Test262.VariableGlobal.enumeration
#print axioms JsProof.Test262.VariableGlobal.writable_iff
#print axioms JsProof.Test262.VariableGlobal.choose_same
#print axioms JsProof.Test262.VariableGlobal.scan
#print axioms JsProof.Test262.VariableGlobal.replace_same
#print axioms JsProof.Test262.VariableGlobal.changes
#print axioms JsProof.Test262.VariableGlobal.stable
#print axioms JsProof.Test262.VariableGlobal.fixed_view
#print axioms JsProof.Test262.VariableGlobal.ambient_marked
#print axioms JsProof.Test262.VariableGlobal.Ready
#print axioms JsProof.Test262.VariableGlobal.ready_next
#print axioms JsProof.Test262.VariableGlobal.next
#print axioms JsProof.Test262.VariableGlobal.live_view
#print axioms JsProof.Test262.VariableGlobal.ordinary_global
#print axioms JsProof.Test262.VariableGlobal.Program
#print axioms JsProof.Test262.VariableGlobal.Mode
#print axioms JsProof.Test262.VariableGlobal.family
#print axioms JsProof.Test262.VariableGlobal.literal
#print axioms JsProof.Test262.VariableGlobal.Compare
#print axioms JsProof.Test262.VariableGlobal.comparisons
#print axioms JsProof.Test262.VariableGlobal.compare_iff
#print axioms JsProof.Test262.VariableGlobal.Denied
#print axioms JsProof.Test262.VariableGlobal.Observed
#print axioms JsProof.Test262.VariableGlobal.agrees
#print axioms JsProof.Test262.VariableGlobal.agrees_iff
#print axioms JsProof.Test262.VariableGlobal.check
#print axioms JsProof.Test262.VariableGlobal.check_iff
#print axioms JsProof.Test262.VariableGlobal.bitOr
#print axioms JsProof.Test262.VariableGlobal.word
#print axioms JsProof.Test262.VariableGlobal.word_ok
#print axioms JsProof.Test262.VariableGlobal.piece
#print axioms JsProof.Test262.VariableGlobal.scanTokens
#print axioms JsProof.Test262.VariableGlobal.lex
#print axioms JsProof.Test262.VariableGlobal.member
#print axioms JsProof.Test262.VariableGlobal.identifier
#print axioms JsProof.Test262.VariableGlobal.leading
#print axioms JsProof.Test262.VariableGlobal.failure
#print axioms JsProof.Test262.VariableGlobal.guardFalse
#print axioms JsProof.Test262.VariableGlobal.alias
#print axioms JsProof.Test262.VariableGlobal.deletion
#print axioms JsProof.Test262.VariableGlobal.numeric
#print axioms JsProof.Test262.VariableGlobal.enumerationRead
#print axioms JsProof.Test262.VariableGlobal.read
#print axioms JsProof.Test262.VariableGlobal.selected
#print axioms JsProof.Test262.VariableGlobal.allowed
#print axioms JsProof.Test262.VariableGlobal.Pass
#print axioms JsProof.Test262.VariableGlobal.pass_both
#print axioms JsProof.Test262.VariableGlobal.pass_sloppy
#print axioms JsProof.Test262.VariableGlobal.replay
#print axioms JsProof.Test262.VariableGlobal.no_strict_delete
#print axioms JsProof.Test262.VariableGlobal.Tests.enumerates
#print axioms JsProof.Test262.VariableGlobal.Tests.escaped
#print axioms JsProof.Test262.VariableGlobal.Tests.escaped_prefix
#print axioms JsProof.Test262.VariableGlobal.Tests.missing_identifier
#print axioms JsProof.Test262.VariableGlobal.Tests.no_reserved
#print axioms JsProof.Test262.VariableGlobal.Tests.no_split
#print axioms JsProof.Test262.VariableGlobal.Tests.not_looped
#print axioms JsProof.Test262.VariableGlobal.Tests.accesses
#print axioms JsProof.Test262.VariableGlobal.Tests.property_differs
#print axioms JsProof.Test262.VariableGlobal.Tests.binding_differs
#print axioms JsProof.Test262.VariableGlobal.Tests.delete_denied
#print axioms JsProof.Test262.VariableGlobal.Tests.no_short_circuit
#print axioms JsProof.Test262.VariableGlobal.Tests.no_strict_deletion
