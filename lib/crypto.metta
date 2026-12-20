; Cryptographic primitives: BIP-340 Schnorr signatures over secp256k1 (NIP-01),
; NIP-44 v2 encryption, constant-time comparison, OS entropy, and owned
; incremental SHA-256 and MD5 (RFC 1321 compatibility digest) hashing over
; exact raw bytes.  A refusal is (crypto:failed KIND DETAIL).

(: __cetta_lib_crypto (-> Atom Atom Atom))
(: crypto:xonly-public-key (-> %Undefined% Atom))
(: crypto:schnorr-sign (-> %Undefined% %Undefined% %Undefined% Atom))
(: crypto:schnorr-verify (-> %Undefined% %Undefined% %Undefined% Atom))
(: crypto:nip44-conversation-key (-> %Undefined% %Undefined% Atom))
(: crypto:nip44-encrypt (-> %Undefined% %Undefined% %Undefined% Atom))
(: crypto:nip44-decrypt (-> %Undefined% %Undefined% Atom))
(: crypto:random-hex (-> %Undefined% Atom))
(: crypto:compare-digest (-> %Undefined% %Undefined% Atom))
(: crypto:env-trimmed-nonempty? (-> %Undefined% Atom))
(: crypto:env-trimmed-compare-digest (-> %Undefined% %Undefined% Atom))
(: crypto:sha256-new (-> Atom))
(: crypto:sha256-update (-> %Undefined% %Undefined% Atom))
(: crypto:sha256-update-slice (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: crypto:sha256-digest (-> %Undefined% Atom))
(: crypto:sha256-hexdigest (-> %Undefined% Atom))
(: crypto:sha256-copy (-> %Undefined% Atom))
(: crypto:sha256-close (-> %Undefined% Atom))
(: crypto:md5-new (-> Atom))
(: crypto:md5-update (-> %Undefined% %Undefined% Atom))
(: crypto:md5-update-slice (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: crypto:md5-digest (-> %Undefined% Atom))
(: crypto:md5-hexdigest (-> %Undefined% Atom))
(: crypto:md5-copy (-> %Undefined% Atom))
(: crypto:md5-close (-> %Undefined% Atom))

; The x-only public key of a 32-byte secret key.
(= (crypto:xonly-public-key $secret)
   (function (chain (eval (__cetta_lib_crypto xonly-public-key ($secret))) $value (return $value))))

; The BIP-340 signature of a message, both in hex, with 32 bytes of auxiliary
; randomness; the same inputs give the same signature.
(= (crypto:schnorr-sign $secret $message $aux)
   (function (chain (eval (__cetta_lib_crypto schnorr-sign ($secret $message $aux))) $value (return $value))))

; True when the signature is a valid BIP-340 signature of the message under
; the x-only public key, and False for any other text.
(= (crypto:schnorr-verify $public $message $signature)
   (function (chain (eval (__cetta_lib_crypto schnorr-verify ($public $message $signature))) $value (return $value))))

; The NIP-44 v2 conversation key of a secret key and a peer's x-only public
; key: HKDF-extract, salted "nip44-v2", of their shared x coordinate.  Both
; sides of a conversation compute the same key.
(= (crypto:nip44-conversation-key $secret $public)
   (function (chain (eval (__cetta_lib_crypto nip44-conversation-key ($secret $public))) $value (return $value))))

; The NIP-44 v2 payload of a plaintext of 1 to 65535 bytes under a
; conversation key and a 32-byte nonce; a fresh nonce for every message.
(= (crypto:nip44-encrypt $key $plaintext $nonce)
   (function (chain (eval (__cetta_lib_crypto nip44-encrypt ($key $plaintext $nonce))) $value (return $value))))

; The plaintext of a NIP-44 v2 payload, or a refusal naming why it does not
; open: crypto:unknown-version, crypto:invalid-payload, crypto:invalid-mac,
; crypto:invalid-padding or crypto:invalid-utf8.
(= (crypto:nip44-decrypt $key $payload)
   (function (chain (eval (__cetta_lib_crypto nip44-decrypt ($key $payload))) $value (return $value))))

; COUNT bytes from the operating system's random source, in hex.
(= (crypto:random-hex $count)
   (function (chain (eval (__cetta_lib_crypto random-hex ($count))) $value (return $value))))

; Constant-time byte comparison of two string or raw-byte operands.
(= (crypto:compare-digest $left $right)
   (function (chain (eval (__cetta_lib_crypto compare-digest ($left $right))) $value (return $value))))

; True when environment variable NAME is set and non-empty after Python
; Unicode whitespace trimming. Secret bytes never leave the host.
(= (crypto:env-trimmed-nonempty? $name)
   (function (chain (eval (__cetta_lib_crypto env-trimmed-nonempty ($name))) $value (return $value))))

; Constant-time comparison of CANDIDATE against the host-owned,
; Python-whitespace-trimmed value of environment variable NAME; False when
; unset or empty after trimming. Secret bytes never leave the host.
(= (crypto:env-trimmed-compare-digest $name $candidate)
   (function (chain (eval (__cetta_lib_crypto env-trimmed-compare-digest ($name $candidate))) $value (return $value))))

; Create an owned incremental SHA-256 hasher handle (NativeHandle crypto-sha256 id).
(= (crypto:sha256-new)
   (function (chain (eval (__cetta_lib_crypto sha256-new ())) $value (return $value))))

; Feed exact raw bytes (byte-string, rank-1 U8 byte vector, or owned fixed
; host-buffer) into HASHER in place without UTF-8 validation.
(= (crypto:sha256-update $hasher $bytes)
   (function (chain (eval (__cetta_lib_crypto sha256-update ($hasher $bytes))) $value (return $value))))

; Feed exact raw bytes [OFFSET, OFFSET + LENGTH) from a byte-string, rank-1 U8
; byte vector, or owned fixed host-buffer into HASHER in place.
(= (crypto:sha256-update-slice $hasher $bytes $offset $length)
   (function (chain (eval (__cetta_lib_crypto sha256-update-slice ($hasher $bytes $offset $length))) $value (return $value))))

; Non-consuming raw 32-byte SHA-256 digest snapshot of HASHER.
(= (crypto:sha256-digest $hasher)
   (function (chain (eval (__cetta_lib_crypto sha256-digest ($hasher))) $value (return $value))))

; Non-consuming 64-character lowercase hexadecimal SHA-256 digest snapshot of HASHER.
(= (crypto:sha256-hexdigest $hasher)
   (function (chain (eval (__cetta_lib_crypto sha256-hexdigest ($hasher))) $value (return $value))))

; Clone HASHER's current state into an independent owned crypto-sha256 handle.
(= (crypto:sha256-copy $hasher)
   (function (chain (eval (__cetta_lib_crypto sha256-copy ($hasher))) $value (return $value))))

; Explicitly close and wipe an owned crypto-sha256 handle.
(= (crypto:sha256-close $hasher)
   (function (chain (eval (__cetta_lib_crypto sha256-close ($hasher))) $value (return $value))))

; Create an owned incremental MD5 (RFC 1321) hasher handle (NativeHandle crypto-md5 id).
(= (crypto:md5-new)
   (function (chain (eval (__cetta_lib_crypto md5-new ())) $value (return $value))))

; Feed exact raw bytes (byte-string, rank-1 U8 byte vector, or owned fixed
; host-buffer) into HASHER in place without UTF-8 validation.
(= (crypto:md5-update $hasher $bytes)
   (function (chain (eval (__cetta_lib_crypto md5-update ($hasher $bytes))) $value (return $value))))

; Feed exact raw bytes [OFFSET, OFFSET + LENGTH) from a byte-string, rank-1 U8
; byte vector, or owned fixed host-buffer into HASHER in place.
(= (crypto:md5-update-slice $hasher $bytes $offset $length)
   (function (chain (eval (__cetta_lib_crypto md5-update-slice ($hasher $bytes $offset $length))) $value (return $value))))

; Non-consuming raw 16-byte MD5 digest snapshot of HASHER.
(= (crypto:md5-digest $hasher)
   (function (chain (eval (__cetta_lib_crypto md5-digest ($hasher))) $value (return $value))))

; Non-consuming 32-character lowercase hexadecimal MD5 digest snapshot of HASHER.
(= (crypto:md5-hexdigest $hasher)
   (function (chain (eval (__cetta_lib_crypto md5-hexdigest ($hasher))) $value (return $value))))

; Clone HASHER's current state into an independent owned crypto-md5 handle.
(= (crypto:md5-copy $hasher)
   (function (chain (eval (__cetta_lib_crypto md5-copy ($hasher))) $value (return $value))))

; Explicitly close and wipe an owned crypto-md5 handle.
(= (crypto:md5-close $hasher)
   (function (chain (eval (__cetta_lib_crypto md5-close ($hasher))) $value (return $value))))
