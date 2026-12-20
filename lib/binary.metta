; Canonical E2-framed byte records. Fields and encoded results are immutable
; fully supported rank-one U8 tensors. The record stores its count followed by
; every field; zero padding completes the final byte. All framing is charged.
; Unpacking rejects noncanonical headers, truncation and trailing data.
; UTF-8 conversion is explicit and preserves embedded NUL.
(: binary:pack-fields (-> %Undefined% %Undefined%))
(: binary:unpack-fields (-> %Undefined% %Undefined%))
(: binary:packed-length (-> %Undefined% %Undefined%))
; packed-length also accepts (Binary:FieldLengths (length ...)): measure
; exactly the same framing without constructing field contents.
(: binary:utf8 (-> %Undefined% %Undefined%))
(: binary:from-utf8 (-> %Undefined% %Undefined%))
; Minimal big-endian nonnegative machine integers; zero has no payload bytes.
(: binary:unsigned (-> %Undefined% %Undefined%))
(: binary:from-unsigned (-> %Undefined% %Undefined%))
; Symbol names are data: these conversions never invoke a source reader.
(: binary:symbol-utf8 (-> %Undefined% %Undefined%))
(: binary:from-symbol-utf8 (-> %Undefined% %Undefined%))
; Tests the actual scalar representation without constructing a byte vector.
(: binary:unsigned? (-> %Undefined% %Undefined%))
; Physical kind for the portable protocol-value profile. Runtime identities,
; internal representations, nonflat symbol names and unknown facts are refused.
; This classification grants no purity, evaluation or ownership authority.
(: binary:value-kind (-> %Undefined% %Undefined%))
; Extended portable-value profile: signed machine integers, F64 scalars and
; owned tensor values in addition to the BV1 kinds. No authority is conferred.
(: binary:portable-kind (-> %Undefined% %Undefined%))
; Strict standard base64 with '=' padding (matching Python's
; base64.b64decode(..., validate=True)): decodes text to a rank-one U8 byte
; vector or (Binary:Fault invalid-base64), and encodes a rank-one U8 byte
; vector back to standard base64 text.
(: binary:base64-decode (-> %Undefined% %Undefined%))
(: binary:base64-encode (-> %Undefined% %Undefined%))
; Raw byte-string bridge without UTF-8 validation (for arbitrary binary files
; passed to fs:write-all or received from fs:read-chunk).
(: binary:raw-bytes (-> %Undefined% %Undefined%))
(: binary:from-raw-bytes (-> %Undefined% %Undefined%))
; Packed little-endian IEEE 754 binary32 vector conversion: decodes a rank-one
; U8 byte vector of length divisible by 4 into a dense rank-one f32 tensor
; (preserving -0.0, subnormals, exact 24-bit mantissas, NaN and +/-Inf), packs
; a dense rank-one f32 tensor back into little-endian U8 bytes, or expands a
; rank-one U8 byte vector directly into an expression of float atoms.
(: binary:from-f32-le (-> %Undefined% %Undefined%))
(: binary:to-f32-le (-> %Undefined% %Undefined%))
(: binary:f32-le-values (-> %Undefined% %Undefined%))
