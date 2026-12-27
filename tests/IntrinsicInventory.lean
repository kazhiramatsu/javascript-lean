import Test262IntrinsicNames

def main : IO Unit := do
  for first in [:128] do
    for name in JsProof.Test262.DescriptorScripts.reserved first do
      unless name.toUTF8[0]?.map UInt8.toNat == some first do
        throw (IO.userError "wrong first byte in intrinsic inventory")
      IO.println name
