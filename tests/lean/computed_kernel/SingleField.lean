/-! The two propositions differ in a single eta-observable field. The
    original proof must be checked, and a negative observation must use
    the equality witness and the declared constructor of this structure. -/

namespace SingleField

structure Packet where
  full : Bool

def emptyPacket : Packet := ⟨false⟩
def fullPacket : Packet := ⟨true⟩

def different : Prop := emptyPacket = fullPacket
theorem same : emptyPacket = emptyPacket := rfl

end SingleField
